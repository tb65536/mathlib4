/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.Analysis.Matrix.GelfandRadius
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The Gelfand radius as an algebra norm

This file uses the Gelfand radius to define an algebra norm on an algebraic extension of a normed
field. Let `K` be a normed field, let `L` be an extension of `K`, and let `x : L`.

## Main definitions

* `gelfandRadiusNorm K L x`: If `x : L` is algebraic over `K`, then the Gelfand radius norm of `x`
  over `K` is the Gelfand radius of multiplication by `x` on any finite subextension containing `x`.
  If `x` is not algebraic over `K`, then the Gelfand radius norm of `x` over `K` is defined as `0`.
* `gelfandRadiusAlgNorm K L`: The Gelfand radius norm as an algebra norm when `L/K` is algebraic.

## Main statements

* `isPowMul_gelfandRadiusNorm`: the Gelfand radius norm is power-multiplicative.
* `gelfandRadiusNorm_algebraMap`: the Gelfand radius norm is invariant under algebra maps.
* `gelfandRadiusNorm_map`: the Gelfand radius norm is invariant under algebra homomorphisms.
-/

variable (K L M : Type*) [NormedField K] [Field L] [Field M] [Algebra K L] [Algebra K M]
  [Algebra L M] [IsScalarTower K L M] {F : Type*} [FunLike F L M] [AlgHomClass F K L M]

section

variable [FiniteDimensional K L] [FiniteDimensional K M]

private local instance [FiniteDimensional L M] : NeZero (Module.finrank L M) :=
  ⟨Module.finrank_pos.ne'⟩

open scoped Matrix.Norms.Operator

/-- The Gelfand radius algebra norm on a finite extension `L` of a normed field `K`.
The norm of `x : L` is defined as the Gelfand radius of multiplication by `x` on `L`. -/
noncomputable def gelfandRadiusNormAux : AlgebraNorm K L where
  toFun x := gelfandRadius (Algebra.leftMulMatrix (Module.finBasis K L) x)
  map_zero' := by rw [map_zero, gelfandRadius_zero]
  add_le' x y := by grw [map_add, ((Commute.all x y).map _).gelfandRadius_add_le]
  neg' x := by rw [map_neg, gelfandRadius_neg]
  mul_le' x y := by grw [map_mul, ((Commute.all x y).map _).gelfandRadius_mul_le]
  eq_zero_of_map_eq_zero' x h := by
    have hx := ((Commute.inv_right_self₀ x).map
      (Algebra.leftMulMatrix (Module.finBasis K L))).gelfandRadius_mul_le
    contrapose! hx
    simp [← map_mul, h, hx]
  smul' x y := by rw [map_smul, gelfandRadius_smul]

variable {L} in
/-- The Gelfand radius norm of `x : L` is the Gelfand radius of multiplication of `x` on `L`.
See `Module.Basis.gelfandRadiusNormAux_apply` for a version taking an arbitrary `K`-basis of `L`. -/
theorem gelfandRadiusNormAux_def (x : L) :
    gelfandRadiusNormAux K L x = gelfandRadius (Algebra.leftMulMatrix (Module.finBasis K L) x) := by
  rfl

@[simp]
theorem gelfandRadiusNormAux_one : gelfandRadiusNormAux K L 1 = 1 := by
  rw [gelfandRadiusNormAux_def, map_one, gelfandRadius_one]

variable {K} in
@[simp]
theorem gelfandRadiusNormAux_eq_norm (x : K) : gelfandRadiusNormAux K K x = ‖x‖ := by
  simpa using map_smul_eq_mul (gelfandRadiusNormAux K K) x 1

/-- The Gelfand radius norm is power-multiplicative. -/
theorem isPowMul_gelfandRadiusNormAux : IsPowMul (gelfandRadiusNormAux K L) := by
  intro x k hk
  simp_rw [gelfandRadiusNormAux_def, map_pow, gelfandRadius_pow]

variable {K L} in
theorem Module.Basis.gelfandRadiusNormAux_apply
    {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L) (x : L) :
    gelfandRadiusNormAux K L x = gelfandRadius (Algebra.leftMulMatrix b x) :=
  ((Algebra.lmul K L) x).gelfandRadius_toMatrix_eq (finBasis K L) b

variable {L} in
/-- The Gelfand radius norm is invariant under algebra maps. -/
@[simp]
theorem gelfandRadiusNormAux_algebraMap (x : L) :
    gelfandRadiusNormAux K M (algebraMap L M x) = gelfandRadiusNormAux K L x := by
  have : FiniteDimensional L M := .of_restrictScalars_finite K L M
  let bKL := Module.finBasis K L
  let bLM := Module.finBasis L M
  rw [(bKL.smulTower bLM).gelfandRadiusNormAux_apply, Algebra.smulTower_leftMulMatrix_algebraMap,
    Matrix.gelfandRadius_blockDiagonal, ciSup_const, bKL.gelfandRadiusNormAux_apply]

variable {M K L} in
omit [Algebra L M] [IsScalarTower K L M] in
/-- The Gelfand radius norm is invariant under algebra homomorphisms. -/
@[simp]
theorem gelfandRadiusNormAux_map (f : F) (x : L) :
    gelfandRadiusNormAux K M (f x) = gelfandRadiusNormAux K L x :=
  let := (AlgHom.ofClass f).toAlgebra
  gelfandRadiusNormAux_algebraMap K M x

variable {K L} in
theorem IsPowMul.le_gelfandRadiusNormAux {F : Type*} [FunLike F L ℝ] [SeminormClass F K L]
    {f : F} (hf : IsPowMul f) (x : L) : f x ≤ gelfandRadiusNormAux K L x := by
  let b := Module.finBasis K L
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, f x ≤ C * ‖Algebra.leftMulMatrix b x‖ := by
    use ‖⇑(b.repr 1)‖ * ∑ i, f (b i)
    intro x
    conv_lhs => rw [← b.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    grw [Finset.map_sum_le_sum]
    simp_rw [map_smul_eq_mul]
    have h : b.repr x = (Algebra.leftMulMatrix b x).mulVec (b.repr 1) := by
      rw [Algebra.leftMulMatrix_mulVec_repr, mul_one]
    grw [norm_le_pi_norm, ← Finset.mul_sum, h, Matrix.linfty_opNorm_mulVec, mul_assoc, mul_comm]
  apply le_gelfandRadius_of_bound _ (C := max C 1)
  intro n
  by_cases! hn : n = 0
  · simp [hn]
  · grw [← hf x hn.pos, hC, map_pow, le_max_left C 1]

variable {K L} in
theorem gelfandRadiusNormAux_eq_iSup_of_finiteDimensional_normal [Normal K L]
    {F : Type*} [FunLike F L ℝ] [AlgebraNormClass F K L] {f : F} (hf : IsPowMul f) (x : L) :
    gelfandRadiusNormAux K L x = ⨆ σ : Gal(L/K), f (σ x) := by
  let F y := ⨆ σ : Gal(L/K), f (σ y)
  let g := gelfandRadiusNormAux K L
  change g x = F x
  have hF y n : F (y ^ n) = F y ^ n := by simp [F, hf.map_pow, Real.iSup_pow]
  have hg : IsPowMul g := isPowMul_gelfandRadiusNormAux K L
  let P (y : L) := minpoly K y
  let d y := (P y).natDegree
  have hPm y : (P y).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral y)
  have hPa y : (P y).aeval y = 0 := minpoly.aeval K y
  have hPs y : ((P y).map (algebraMap K L)).Splits := Normal.splits' y
  have hPd y : d y ≤ Module.finrank K L := minpoly.natDegree_le y
  have h y z (hz : z ∈ ((P y).map (algebraMap K L)).roots) : f z ≤ F y := by
    obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Polynomial.mem_aroots.mp hz).2 -- add aeval_eq_zero_of_mem_aroots
    exact Finite.le_ciSup (fun σ ↦ f (σ y)) σ
  replace h y k : f (((P y).map (algebraMap K L)).coeff k) ≤ F y ^ (d y - k) * (d y).choose k := by
    let : NormedCommRing L := { __ := (RingNorm.ofClass f).toNormedRing, __ := ‹Field L› }
    have : NormOneClass L := { norm_one := hf.map_one }
    exact Polynomial.coeff_le_of_roots_le k (hPm y) (hPs y) (h y)
  replace h y k : g (algebraMap K L ((P y).coeff k)) ≤ F y ^ (d y - k) * (d y).choose k := by
    simpa [Algebra.algebraMap_eq_smul_one, map_smul_eq_mul, IsPowMul.map_one, hf, hg] using h y k
  replace h y : 2 * g y ^ d y ≤ (g y + F y) ^ d y := by
    specialize hPa y
    simp_rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (hPm y).coeff_natDegree,
      one_smul, Algebra.smul_def', mul_comm, add_eq_zero_iff_eq_neg'] at hPa
    grw [add_pow, Finset.sum_range_succ, tsub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one, two_mul, add_le_add_iff_right, ← hg.map_pow, hPa, map_neg_eq_map,
      Finset.map_sum_le_sum, map_mul_le_mul, h]
    simp [hg.map_pow, mul_assoc, d]
  replace h y : g y ≤ 2 ^ Module.finrank K L * F y := by
    specialize h y
    grw [← hPd y]
    · sorry
    · norm_num
    · sorry
  replace h (n : ℕ) : g x ≤ 2 ^ (Module.finrank K L / n : ℝ) * F x := by
    specialize h (x ^ n)
    sorry
  replace h : g x ≤ F x :=
    ge_of_tendsto' (by simpa using (((Real.continuous_const_rpow).tendsto' 0 1 (Real.rpow_zero 2)).comp
      (tendsto_const_div_atTop_nhds_zero_nat _)).mul_const (F x)) h
  refine le_antisymm h (ciSup_le fun σ ↦ ?_)
  let fσ := (AlgebraNorm.ofClass f).comp σ.toAlgHom σ.injective
  have hfσ : IsPowMul fσ := hf.comp (IsPowMul.ofHom σ)
  exact hfσ.le_gelfandRadiusNormAux x

end

public section

section gelfandRadiusNorm

open IntermediateField

open Classical in
/-- If `x : L` is algebraic over `K`, then the Gelfand radius norm of `x` over `K` is the Gelfand
radius of multiplication by `x` on any finite subextension containing `x`. If `x` is not algebraic
over `K`, then the Gelfand radius norm of `x` over `K` is defined as `0`. -/
noncomputable def gelfandRadiusNorm (x : L) : ℝ :=
  if hx : IsIntegral K x then
    haveI := adjoin.finiteDimensional hx
    gelfandRadiusNormAux K K⟮x⟯ (AdjoinSimple.gen K x)
  else 0

variable {K L} in
theorem gelfandRadiusNorm_eq_zero {x : L} (hx : ¬ IsIntegral K x) : gelfandRadiusNorm K L x = 0 :=
  dite_eq_right hx

variable {K L} in
private theorem IsIntegral.gelfandRadiusNorm_eq {x : L} (hx : IsIntegral K x) :
    haveI := adjoin.finiteDimensional hx
    gelfandRadiusNorm K L x = gelfandRadiusNormAux K K⟮x⟯ (AdjoinSimple.gen K x) :=
  dite_eq_left hx

variable {L} in
private theorem FiniteDimensional.gelfandRadiusNorm_eq [FiniteDimensional K L] (x : L) :
    gelfandRadiusNorm K L x = gelfandRadiusNormAux K L x :=
  (Algebra.IsIntegral.isIntegral x).gelfandRadiusNorm_eq.trans
    (gelfandRadiusNormAux_algebraMap K L (AdjoinSimple.gen K x)).symm

variable {K L} in
open scoped Matrix.Norms.Operator in
theorem Module.Basis.gelfandRadiusNorm_apply
    {ι : Type*} [DecidableEq ι] [Fintype ι] (b : Module.Basis ι K L) (x : L) :
    gelfandRadiusNorm K L x = gelfandRadius (Algebra.leftMulMatrix b x) := by
  have : FiniteDimensional K L := b.finiteDimensional_of_finite
  rw [FiniteDimensional.gelfandRadiusNorm_eq K x, b.gelfandRadiusNormAux_apply]

variable {L} in
open scoped Matrix.Norms.Operator in
@[deprecated Module.Basis.gelfandRadiusNorm_apply +typeChanged (since := "2026-11-12")]
theorem gelfandRadiusNorm_def [FiniteDimensional K L] (x : L) :
    gelfandRadiusNorm K L x = gelfandRadius (Algebra.leftMulMatrix (Module.finBasis K L) x) :=
  (Module.finBasis K L).gelfandRadiusNorm_apply x

variable {L} in
/-- The Gelfand radius norm is invariant under algebra maps. -/
@[simp]
theorem gelfandRadiusNorm_algebraMap (x : L) :
    gelfandRadiusNorm K M (algebraMap L M x) = gelfandRadiusNorm K L x := by
  by_cases h : IsIntegral K x
  · have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional h
    have : FiniteDimensional K K⟮algebraMap L M x⟯ := adjoin.finiteDimensional h.algebraMap
    rw [h.gelfandRadiusNorm_eq, h.algebraMap.gelfandRadiusNorm_eq]
    let f := IsScalarTower.toAlgHom K L M
    have hf : K⟮x⟯.map f = K⟮algebraMap L M x⟯ := by
      rw [adjoin_map, Set.image_singleton, IsScalarTower.toAlgHom_apply]
    exact gelfandRadiusNormAux_map ((equivMap K⟮x⟯ f).trans (equivOfEq hf)) (AdjoinSimple.gen K x)
  · rw [gelfandRadiusNorm_eq_zero h, gelfandRadiusNorm_eq_zero (mt isIntegral_algebraMap_iff.mp h)]

variable {K L M} in
omit [Algebra L M] [IsScalarTower K L M] in
/-- The Gelfand radius norm is invariant under algebra homomorphisms. -/
@[simp]
theorem gelfandRadiusNorm_map (f : F) (x : L) :
    gelfandRadiusNorm K M (f x) = gelfandRadiusNorm K L x :=
  let := (AlgHom.ofClass f).toAlgebra
  gelfandRadiusNorm_algebraMap K M x

variable {K L} in
private theorem IntermediateField.gelfandRadiusNorm_eq
    (E : IntermediateField K L) [FiniteDimensional K E] (x : L) (y : E) (h : x = y) :
    gelfandRadiusNorm K L x = gelfandRadiusNormAux K E y := by
  rw [h, ← E.algebraMap_apply, gelfandRadiusNorm_algebraMap, FiniteDimensional.gelfandRadiusNorm_eq]

variable {L} in
theorem gelfandRadiusNorm_nonneg (x : L) : 0 ≤ gelfandRadiusNorm K L x := by
  by_cases hx : IsIntegral K x
  · rw [hx.gelfandRadiusNorm_eq]
    apply apply_nonneg
  · rw [gelfandRadiusNorm_eq_zero hx]

namespace Mathlib.Meta.Positivity

open scoped Qq
/-- The `positivity` extension which identifies expressions of the form `gelfandRadiusNorm a`. -/
@[positivity gelfandRadiusNorm _ _ _]
meta def evalGelfandRadiusNorm : PositivityExt where eval {u α} _ pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@gelfandRadiusNorm $K $L $FK $FL $AKL $a) =>
    assertInstancesCommute
    pure (.nonnegative q(gelfandRadiusNorm_nonneg $K $a))
  | _, _, _ => throwError "not gelfandRadiusNorm"

end Mathlib.Meta.Positivity

@[simp]
theorem gelfandRadiusNorm_zero : gelfandRadiusNorm K L 0 = 0 := by
  rw [gelfandRadiusNorm_eq ⊥ 0 0 rfl, map_zero]

@[simp]
theorem gelfandRadiusNorm_one : gelfandRadiusNorm K L 1 = 1 := by
  rw [gelfandRadiusNorm_eq ⊥ 1 1 rfl, gelfandRadiusNormAux_one]

variable {L} in
@[simp]
theorem gelfandRadiusNorm_neg (x : L) : gelfandRadiusNorm K L (-x) = gelfandRadiusNorm K L x := by
  by_cases hx : IsIntegral K x
  · have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hx
    rw [K⟮x⟯.gelfandRadiusNorm_eq x (AdjoinSimple.gen K x) rfl,
      K⟮x⟯.gelfandRadiusNorm_eq (-x) (-AdjoinSimple.gen K x) rfl, map_neg_eq_map]
  · rw [gelfandRadiusNorm_eq_zero, gelfandRadiusNorm_eq_zero hx]
    contrapose hx
    simpa using hx.neg

variable {K L} in
@[simp]
theorem gelfandRadiusNorm_smul (x : K) (y : L) :
    gelfandRadiusNorm K L (x • y) = ‖x‖ * gelfandRadiusNorm K L y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : IsIntegral K y
  · have : FiniteDimensional K K⟮y⟯ := adjoin.finiteDimensional hy
    rw [K⟮y⟯.gelfandRadiusNorm_eq y (AdjoinSimple.gen K y) rfl,
      K⟮y⟯.gelfandRadiusNorm_eq (x • y) (x • AdjoinSimple.gen K y) rfl, map_smul_eq_mul]
  · rw [gelfandRadiusNorm_eq_zero, gelfandRadiusNorm_eq_zero hy, mul_zero]
    contrapose hy
    simpa [hx] using hy.smul x⁻¹

variable {K} in
@[simp]
theorem gelfandRadiusNorm_eq_norm (x : K) : gelfandRadiusNorm K K x = ‖x‖ := by
  simpa using gelfandRadiusNorm_smul x (1 : K)

variable {K L} in
theorem gelfandRadiusNorm_add_le {x y : L} (h : IsIntegral K x ∨ IsIntegral K y) :
    gelfandRadiusNorm K L (x + y) ≤ gelfandRadiusNorm K L x + gelfandRadiusNorm K L y := by
  by_cases hxy : IsIntegral K (x + y); swap
  · rw [gelfandRadiusNorm_eq_zero hxy]
    positivity
  have (hy : IsIntegral K y) : IsIntegral K x := by simpa using hxy.sub hy
  have (hx : IsIntegral K x) : IsIntegral K y := by simpa using hxy.sub hx
  have : FiniteDimensional K K⟮x, y⟯ := finiteDimensional_adjoin_pair (by grind) (by grind)
  rw [K⟮x, y⟯.gelfandRadiusNorm_eq x (AdjoinPair.gen₁ K x y) rfl,
    K⟮x, y⟯.gelfandRadiusNorm_eq y (AdjoinPair.gen₂ K x y) rfl,
    K⟮x, y⟯.gelfandRadiusNorm_eq (x + y) (AdjoinPair.gen₁ K x y + AdjoinPair.gen₂ K x y) rfl]
  apply map_add_le_add

variable {K L} in
theorem gelfandRadiusNorm_mul_le {x y : L} (h : IsIntegral K x ∨ IsIntegral K y) :
    gelfandRadiusNorm K L (x * y) ≤ gelfandRadiusNorm K L x * gelfandRadiusNorm K L y := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  by_cases hxy : IsIntegral K (x * y); swap
  · rw [gelfandRadiusNorm_eq_zero hxy]
    positivity
  have (hy : IsIntegral K y) : IsIntegral K x := by simpa [hy0] using hxy.div hy
  have (hx : IsIntegral K x) : IsIntegral K y := by simpa [hx0] using hxy.div hx
  have : FiniteDimensional K K⟮x, y⟯ := finiteDimensional_adjoin_pair (by grind) (by grind)
  rw [K⟮x, y⟯.gelfandRadiusNorm_eq x (AdjoinPair.gen₁ K x y) rfl,
    K⟮x, y⟯.gelfandRadiusNorm_eq y (AdjoinPair.gen₂ K x y) rfl,
    K⟮x, y⟯.gelfandRadiusNorm_eq (x * y) (AdjoinPair.gen₁ K x y * AdjoinPair.gen₂ K x y) rfl]
  apply map_mul_le_mul

variable {K L} in
theorem eq_zero_of_gelfandRadiusNorm_eq_zero {x : L} (hx : IsIntegral K x)
    (hx0 : gelfandRadiusNorm K L x = 0) : x = 0 := by
  rw [hx.gelfandRadiusNorm_eq] at hx0
  exact Subtype.ext_iff.mp (eq_zero_of_map_eq_zero _ hx0)

/-- The Gelfand radius norm is power-multiplicative. -/
theorem isPowMul_gelfandRadiusNorm : IsPowMul (gelfandRadiusNorm K L) := by
  intro x k hk
  by_cases hx : IsIntegral K x
  · have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hx
    rw [K⟮x⟯.gelfandRadiusNorm_eq x (AdjoinSimple.gen K x) rfl,
      K⟮x⟯.gelfandRadiusNorm_eq (x ^ k) (AdjoinSimple.gen K x ^ k) rfl,
      isPowMul_gelfandRadiusNormAux K K⟮x⟯ (AdjoinSimple.gen K x) hk]
  · rw [gelfandRadiusNorm_eq_zero hx, gelfandRadiusNorm_eq_zero, zero_pow (by grind)]
    contrapose hx
    exact hx.of_pow hk

variable {K L} in
theorem IsPowMul.le_gelfandRadiusNorm {F : Type*} [FunLike F L ℝ] [SeminormClass F K L]
    {f : F} (hf : IsPowMul f) {x : L} (hx : IsIntegral K x) : f x ≤ gelfandRadiusNorm K L x := by
  have : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional hx
  rw [hx.gelfandRadiusNorm_eq]
  let g := (Seminorm.ofClass f).comp K⟮x⟯.val.toLinearMap
  have hg : IsPowMul g := hf.comp (.ofHom K⟮x⟯.val)
  exact hg.le_gelfandRadiusNormAux (AdjoinSimple.gen K x)

variable {K L} in
theorem gelfandRadiusNorm_eq_iSup_of_finiteDimensional_normal [Normal K L]
    {F : Type*} [FunLike F L ℝ] [AlgebraNormClass F K L] {f : F} (hf : IsPowMul f) (x : L) :
    gelfandRadiusNorm K L x = ⨆ σ : Gal(L/K), f (σ x) := by
  have h1 (σ : Gal(L/K)) : f (σ x) ≤ gelfandRadiusNorm K L x := by
    let fσ := (AlgebraNorm.ofClass f).comp σ.toAlgHom σ.injective
    have hfσ : IsPowMul fσ := hf.comp (IsPowMul.ofHom σ)
    exact hfσ.le_gelfandRadiusNorm (Algebra.IsIntegral.isIntegral x)
  have h2 : BddAbove (Set.range fun σ : Gal(L/K) ↦ f (σ x)) := by
    refine ⟨gelfandRadiusNorm K L x, ?_⟩
    rintro - ⟨σ, rfl⟩
    exact h1 σ
  refine le_antisymm ?_ (ciSup_le h1)
  let E : IntermediateField K L := IntermediateField.normalClosure K K⟮x⟯ L
  let f' : AlgebraNorm K E := (AlgebraNorm.ofClass f).restriction E.toSubalgebra
  have hf' : IsPowMul f' := hf.comp (.ofHom E.subtype)
  let x' : E := ⟨x, sorry⟩
  have hx' : algebraMap E L x' = x := rfl
  have := gelfandRadiusNormAux_eq_iSup_of_finiteDimensional_normal hf' x'
  rw [E.gelfandRadiusNorm_eq x x' rfl,
    gelfandRadiusNormAux_eq_iSup_of_finiteDimensional_normal hf']
  refine ciSup_le fun σ ↦ le_ciSup_of_le h2 (σ.liftNormal L) ?_
  rw [← hx', AlgEquiv.liftNormal_commutes]
  rfl

end gelfandRadiusNorm

section gelfandRadiusAlgNorm

variable [Algebra.IsAlgebraic K L] [Algebra.IsAlgebraic K M]

open Algebra.IsIntegral in
/-- The Gelfand radius norm as an algebra norm when `L/K` is algebraic. -/
noncomputable def gelfandRadiusAlgNorm : AlgebraNorm K L where
  toFun := gelfandRadiusNorm K L
  map_zero' := gelfandRadiusNorm_zero K L
  add_le' x _ := gelfandRadiusNorm_add_le (Or.inl (isIntegral x))
  neg' := gelfandRadiusNorm_neg K
  mul_le' x _ := gelfandRadiusNorm_mul_le (Or.inl (isIntegral x))
  eq_zero_of_map_eq_zero' x := eq_zero_of_gelfandRadiusNorm_eq_zero (isIntegral x)
  smul' := gelfandRadiusNorm_smul

variable {L} in
theorem gelfandRadiusAlgNorm_def (x : L) :
    gelfandRadiusAlgNorm K L x = gelfandRadiusNorm K L x := by
  rfl

variable {L} in
/-- The Gelfand radius norm is invariant under algebra maps. -/
@[simp]
theorem gelfandRadiusAlgNorm_algebraMap (x : L) :
    gelfandRadiusAlgNorm K M (algebraMap L M x) = gelfandRadiusAlgNorm K L x :=
  gelfandRadiusNorm_algebraMap K M x

variable {K L M} in
omit [Algebra L M] [IsScalarTower K L M] in
/-- The Gelfand radius norm is invariant under algebra homomorphisms. -/
@[simp]
theorem gelfandRadiusAlgNorm_map (f : F) (x : L) :
    gelfandRadiusAlgNorm K M (f x) = gelfandRadiusAlgNorm K L x :=
  gelfandRadiusNorm_map f x

@[simp]
theorem gelfandRadiusAlgNorm_one : gelfandRadiusAlgNorm K L (1 : L) = 1 :=
  gelfandRadiusNorm_one K L

variable {K} in
@[simp]
theorem gelfandRadiusAlgNorm_eq_norm (x : K) : gelfandRadiusAlgNorm K K x = ‖x‖ := by
  simpa using map_smul_eq_mul (gelfandRadiusAlgNorm K K) x 1

/-- The Gelfand radius norm is power-multiplicative. -/
theorem isPowMul_gelfandRadiusAlgNorm : IsPowMul (gelfandRadiusAlgNorm K L) :=
  isPowMul_gelfandRadiusNorm K L

end gelfandRadiusAlgNorm

end
