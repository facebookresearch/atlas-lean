/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Trunc

/-!
# Taylor series of analytic functions of several variables

Let `𝕜` be a nontrivially normed field and `σ` a finite type.

* `MultilinearMap.diagonalMvPolynomial L`: for a multilinear map `L : (σ → R) ^ m → R` over a
  commutative semiring, the homogeneous polynomial of degree `m` whose value at `v` is
  `L (v, …, v)`.
* `AnalyticAt.iteratedDeriv_comp_add_smul`: for `f` analytic at `x` with complete codomain, the
  `m`-th derivative of `t ↦ f (x + t • v)` at `0` is `iteratedFDeriv 𝕜 m f x (v, …, v)`.
* `mvTaylorTerm m f x`: the homogeneous Taylor term of degree `m` of `f : (σ → 𝕜) → 𝕜` at `x`,
  with value `(m !)⁻¹ * iteratedFDeriv 𝕜 m f x (v, …, v)` at `v`.
* `mvTaylorSeries f x`: the Taylor series of `f` at `x`, the multivariate power series whose
  homogeneous component of degree `m` is `mvTaylorTerm m f x`. It depends only on the germ of `f`
  at `x`. Over a complete field of characteristic zero, if `f` has a power series on the ball of
  radius `r` around `x`, the values at `v` of the Taylor terms sum to `f (x + v)` for every `v` in
  the ball of radius `r` around `0`.
* `analyticAtSubalgebra 𝕜 E A x`: the subalgebra of functions `E → A` analytic at `x`.
* `mvTaylorSeriesAlgHom x`: over a complete field of characteristic zero, the Taylor series at `x`
  is an algebra map `analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x →ₐ[𝕜] MvPowerSeries σ 𝕜`.

For `𝕜 = ℂ`, `σ = Fin n` and `x = 0` these are `MathlibExt.SeveralComplexVariables.taylorSeries`
and `taylorHomogeneousPart`; the identification is in
`MathlibExt/Analysis/Complex/SeveralVariables/Germ/MvTaylorSeries.lean`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Nat Topology

/-! ### Diagonal polynomials of multilinear maps -/

namespace MultilinearMap

variable {R σ : Type*} [CommSemiring R] [Fintype σ] {m : ℕ}

/-- The diagonal polynomial of a multilinear map `L : (σ → R) ^ m → R`: the polynomial
`∑ u : Fin m → σ, C (L fun j ↦ Pi.basisFun R σ (u j)) * ∏ j, X (u j)`. -/
def diagonalMvPolynomial (L : (Fin m → σ → R) →ₘₗ[R] R) :
    MvPolynomial σ R :=
  ∑ u : Fin m → σ,
    MvPolynomial.C (L fun j ↦ Pi.basisFun R σ (u j)) * ∏ j, MvPolynomial.X (u j)

/-- The value of the diagonal polynomial of `L` at `v` is `L (fun _ ↦ v)`. -/
theorem eval_diagonalMvPolynomial (L : (Fin m → σ → R) →ₘₗ[R] R) (v : σ → R) :
    MvPolynomial.eval v L.diagonalMvPolynomial = L fun _ ↦ v := by
  classical
  have hv : (fun _ : Fin m ↦ v) = fun _ ↦ ∑ i, v i • Pi.basisFun R σ i := by
    funext _
    simpa using ((Pi.basisFun R σ).sum_repr v).symm
  rw [hv, L.map_sum, diagonalMvPolynomial, _root_.map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [L.map_smul_univ, MvPolynomial.eval_mul, MvPolynomial.eval_C, map_prod, smul_eq_mul,
    mul_comm]
  simp

/-- The diagonal polynomial of a multilinear map on `m` arguments is homogeneous of degree `m`. -/
theorem isHomogeneous_diagonalMvPolynomial (L : (Fin m → σ → R) →ₘₗ[R] R) :
    L.diagonalMvPolynomial.IsHomogeneous m := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ ↦ ?_
  have h : (∏ j, MvPolynomial.X (u j) : MvPolynomial σ R).IsHomogeneous m := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun j ↦ MvPolynomial.X (u j))
      (fun _ ↦ 1) fun j _ ↦ MvPolynomial.isHomogeneous_X R (u j)
  exact h.C_mul _

end MultilinearMap

/-! ### Iterated derivatives along lines -/

section Line

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Let `f : E → F` be analytic at `x`, with `F` complete. The `m`-th derivative at `0` of
`t ↦ f (x + t • v)` is `iteratedFDeriv 𝕜 m f x (fun _ ↦ v)`. -/
theorem AnalyticAt.iteratedDeriv_comp_add_smul [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt 𝕜 f x) (v : E) (m : ℕ) :
    iteratedDeriv m (fun t : 𝕜 ↦ f (x + t • v)) 0 = iteratedFDeriv 𝕜 m f x fun _ ↦ v := by
  obtain ⟨p, r, hp⟩ := hf
  have hshift : HasFPowerSeriesOnBall (fun y ↦ f (x + y)) p 0 r := by
    convert hp.comp_sub (-x) using 1 <;> simp [sub_eq_add_neg, add_comm]
  let g : 𝕜 →L[𝕜] E := (ContinuousLinearMap.id 𝕜 𝕜).smulRight v
  have hline : HasFPowerSeriesOnBall ((fun y ↦ f (x + y)) ∘ g)
      (p.compContinuousLinearMap g) 0 (r / ‖g‖ₑ) :=
    (show HasFPowerSeriesOnBall (fun y ↦ f (x + y)) p (g 0) r by simpa using hshift)
      |>.compContinuousLinearMap
  have hcomp : (p.compContinuousLinearMap g) m (fun _ ↦ (1 : 𝕜)) = p m fun _ ↦ v := by
    change p m (fun _ ↦ g 1) = p m fun _ ↦ v
    simp [g]
  rw [← hp.factorial_smul v m, ← hcomp, hline.factorial_smul (1 : 𝕜) m,
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

/-- Over a complete field of characteristic zero, for `f g : E → 𝕜` analytic at `x`, the
normalized `m`-th iterated derivatives on the diagonal satisfy the Cauchy product formula
`(m !)⁻¹ D^m (f * g) x (v, …, v) =
∑ i ∈ range (m + 1), ((i !)⁻¹ D^i f x (v, …, v)) * (((m - i) !)⁻¹ D^(m - i) g x (v, …, v))`. -/
theorem AnalyticAt.iteratedFDeriv_mul_diagonal [CompleteSpace 𝕜] [CharZero 𝕜] {f g : E → 𝕜}
    {x : E} (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) (v : E) (m : ℕ) :
    (m ! : 𝕜)⁻¹ * iteratedFDeriv 𝕜 m (f * g) x (fun _ ↦ v) =
      ∑ i ∈ Finset.range (m + 1), ((i ! : 𝕜)⁻¹ * iteratedFDeriv 𝕜 i f x fun _ ↦ v) *
        (((m - i)! : 𝕜)⁻¹ * iteratedFDeriv 𝕜 (m - i) g x fun _ ↦ v) := by
  have hline (h : E → 𝕜) (hh : AnalyticAt 𝕜 h x) :
      AnalyticAt 𝕜 (fun t : 𝕜 ↦ h (x + t • v)) 0 := by
    have : AnalyticAt 𝕜 (fun t : 𝕜 ↦ x + t • v) 0 := by fun_prop
    exact hh.comp_of_eq this (by simp)
  have hfline : ContDiffAt 𝕜 m (fun t : 𝕜 ↦ f (x + t • v)) 0 :=
    (hline f hf).contDiffAt.of_le le_top
  have hgline : ContDiffAt 𝕜 m (fun t : 𝕜 ↦ g (x + t • v)) 0 :=
    (hline g hg).contDiffAt.of_le le_top
  rw [← (hf.mul hg).iteratedDeriv_comp_add_smul v m]
  simp_rw [← hf.iteratedDeriv_comp_add_smul v, ← hg.iteratedDeriv_comp_add_smul v]
  change (m ! : 𝕜)⁻¹ * iteratedDeriv m ((fun t : 𝕜 ↦ f (x + t • v)) *
    fun t : 𝕜 ↦ g (x + t • v)) 0 = _
  rw [iteratedDeriv_mul hfline hgline, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_choose 𝕜 him]
  field_simp [Nat.factorial_ne_zero]

end Line

/-! ### Taylor terms and Taylor series -/

section Taylor

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {σ : Type*} [Fintype σ]

/-- The degree-`m` Taylor term of `f : (σ → 𝕜) → 𝕜` at `x`: the polynomial
`(m ! : 𝕜)⁻¹ • (iteratedFDeriv 𝕜 m f x).toMultilinearMap.diagonalMvPolynomial`. -/
def mvTaylorTerm (m : ℕ) (f : (σ → 𝕜) → 𝕜) (x : σ → 𝕜) : MvPolynomial σ 𝕜 :=
  (m ! : 𝕜)⁻¹ • (iteratedFDeriv 𝕜 m f x).toMultilinearMap.diagonalMvPolynomial

/-- `mvTaylorTerm m f x` is homogeneous of degree `m`. -/
theorem isHomogeneous_mvTaylorTerm (m : ℕ) (f : (σ → 𝕜) → 𝕜) (x : σ → 𝕜) :
    (mvTaylorTerm m f x).IsHomogeneous m :=
  (MvPolynomial.homogeneousSubmodule σ 𝕜 m).smul_mem _
    (MultilinearMap.isHomogeneous_diagonalMvPolynomial _)

/-- The value of `mvTaylorTerm m f x` at `v` is `(m !)⁻¹ * iteratedFDeriv 𝕜 m f x (fun _ ↦ v)`. -/
theorem eval_mvTaylorTerm (m : ℕ) (f : (σ → 𝕜) → 𝕜) (x v : σ → 𝕜) :
    MvPolynomial.eval v (mvTaylorTerm m f x) = (m ! : 𝕜)⁻¹ * iteratedFDeriv 𝕜 m f x fun _ ↦ v := by
  rw [mvTaylorTerm, MvPolynomial.smul_eval, MultilinearMap.eval_diagonalMvPolynomial]
  rfl

omit [Fintype σ] in
/-- Two polynomials over `𝕜` with the same values are equal; `𝕜` is infinite. -/
private theorem mvPolynomial_eq_of_eval {p q : MvPolynomial σ 𝕜}
    (h : ∀ v, MvPolynomial.eval v p = MvPolynomial.eval v q) : p = q :=
  MvPolynomial.funext h

/-- Taylor terms depend only on the germ: if `f = g` near `x`, then
`mvTaylorTerm m f x = mvTaylorTerm m g x`. -/
theorem mvTaylorTerm_congr {f g : (σ → 𝕜) → 𝕜} {x : σ → 𝕜} (h : f =ᶠ[𝓝 x] g) (m : ℕ) :
    mvTaylorTerm m f x = mvTaylorTerm m g x := by
  rw [mvTaylorTerm, mvTaylorTerm, (h.iteratedFDeriv 𝕜 m).self_of_nhds]

/-- The degree-`0` Taylor term of `f` at `x` is the constant `C (f x)`. -/
@[simp]
theorem mvTaylorTerm_zero (f : (σ → 𝕜) → 𝕜) (x : σ → 𝕜) :
    mvTaylorTerm 0 f x = MvPolynomial.C (f x) :=
  mvPolynomial_eq_of_eval fun v ↦ by simp [eval_mvTaylorTerm]

/-- The Taylor terms of a constant function `fun _ ↦ c` are `C c` in degree `0` and `0` in every
positive degree. -/
theorem mvTaylorTerm_const (m : ℕ) (c : 𝕜) (x : σ → 𝕜) :
    mvTaylorTerm m (fun _ ↦ c) x = if m = 0 then MvPolynomial.C c else 0 := by
  split_ifs with hm
  · subst hm
    exact mvTaylorTerm_zero _ x
  · rw [mvTaylorTerm, iteratedFDeriv_const_of_ne hm c]
    simp [MultilinearMap.diagonalMvPolynomial]

/-- For `f` and `g` of class `C^m` at `x`,
`mvTaylorTerm m (f + g) x = mvTaylorTerm m f x + mvTaylorTerm m g x`. -/
theorem mvTaylorTerm_add {f g : (σ → 𝕜) → 𝕜} {x : σ → 𝕜} {m : ℕ} (hf : ContDiffAt 𝕜 m f x)
    (hg : ContDiffAt 𝕜 m g x) :
    mvTaylorTerm m (f + g) x = mvTaylorTerm m f x + mvTaylorTerm m g x :=
  mvPolynomial_eq_of_eval fun v ↦ by
    simp only [MvPolynomial.eval_add, eval_mvTaylorTerm, iteratedFDeriv_add_apply hf hg]
    rw [← mul_add]
    rfl

/-- Over a complete field of characteristic zero, for `f` and `g` analytic at `x`,
`mvTaylorTerm m (f * g) x =
∑ i ∈ Finset.range (m + 1), mvTaylorTerm i f x * mvTaylorTerm (m - i) g x`. -/
theorem mvTaylorTerm_mul [CompleteSpace 𝕜] [CharZero 𝕜] {f g : (σ → 𝕜) → 𝕜} {x : σ → 𝕜}
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) (m : ℕ) :
    mvTaylorTerm m (f * g) x =
      ∑ i ∈ Finset.range (m + 1), mvTaylorTerm i f x * mvTaylorTerm (m - i) g x :=
  mvPolynomial_eq_of_eval fun v ↦ by
    simp only [eval_mvTaylorTerm, map_sum, MvPolynomial.eval_mul]
    exact hf.iteratedFDeriv_mul_diagonal hg v m

/-- `iteratedDeriv m (fun t ↦ a + t * b) 0` is `a` for `m = 0`, `b` for `m = 1` and `0` for
`m ≥ 2`. -/
private theorem iteratedDeriv_add_mul_const (m : ℕ) (a b : 𝕜) :
    iteratedDeriv m (fun t : 𝕜 ↦ a + t * b) 0 = if m = 0 then a else if m = 1 then b else 0 := by
  have hc : ContDiffAt 𝕜 m (fun _ : 𝕜 ↦ a) 0 := contDiffAt_const
  have hl : ContDiffAt 𝕜 m (fun t : 𝕜 ↦ t * b) 0 := by fun_prop
  rw [show (fun t : 𝕜 ↦ a + t * b) = (fun _ : 𝕜 ↦ a) + fun t : 𝕜 ↦ t * b from rfl,
    iteratedDeriv_add hc hl, iteratedDeriv_mul_const_field (fun t : 𝕜 ↦ t) b,
    iteratedDeriv_const, iteratedDeriv_fun_id]
  by_cases h0 : m = 0 <;> by_cases h1 : m = 1 <;> simp [h0, h1]

/-- Over a complete field, the Taylor terms of the coordinate function `fun y ↦ y i` at `x` are
`C (x i)` in degree `0`, `X i` in degree `1` and `0` in every degree `m ≥ 2`. -/
theorem mvTaylorTerm_apply_coord [CompleteSpace 𝕜] (m : ℕ) (x : σ → 𝕜) (i : σ) :
    mvTaylorTerm m (fun y : σ → 𝕜 ↦ y i) x =
      if m = 0 then MvPolynomial.C (x i) else if m = 1 then MvPolynomial.X i else 0 := by
  refine mvPolynomial_eq_of_eval fun v ↦ ?_
  have hproj : AnalyticAt 𝕜 (fun y : σ → 𝕜 ↦ y i) x :=
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ ↦ 𝕜) i).analyticAt x
  rw [eval_mvTaylorTerm, ← hproj.iteratedDeriv_comp_add_smul v m]
  change (m ! : 𝕜)⁻¹ * iteratedDeriv m (fun t : 𝕜 ↦ x i + t * v i) 0 = _
  rw [iteratedDeriv_add_mul_const]
  by_cases h0 : m = 0 <;> by_cases h1 : m = 1 <;> simp [h0, h1]

/-- The Taylor series of `f : (σ → 𝕜) → 𝕜` at `x`: the power series whose coefficient at `d` is
the coefficient at `d` of `mvTaylorTerm d.degree f x`. -/
def mvTaylorSeries (f : (σ → 𝕜) → 𝕜) (x : σ → 𝕜) : MvPowerSeries σ 𝕜 :=
  fun d ↦ (mvTaylorTerm d.degree f x).coeff d

/-- `coeff d (mvTaylorSeries f x) = (mvTaylorTerm d.degree f x).coeff d`. -/
theorem coeff_mvTaylorSeries (f : (σ → 𝕜) → 𝕜) (x : σ → 𝕜) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (mvTaylorSeries f x) = (mvTaylorTerm d.degree f x).coeff d := rfl

/-- The homogeneous component of degree `m` of `mvTaylorSeries f x` is `mvTaylorTerm m f x`. -/
theorem homogeneousComponent_mvTaylorSeries (f : (σ → 𝕜) → 𝕜) (x : σ → 𝕜) (m : ℕ) :
    MvPowerSeries.homogeneousComponent m (mvTaylorSeries f x) = (mvTaylorTerm m f x : _) := by
  ext d
  rw [MvPowerSeries.coeff_homogeneousComponent, MvPolynomial.coeff_coe, coeff_mvTaylorSeries]
  split_ifs with hd
  · rw [hd]
  · exact ((isHomogeneous_mvTaylorTerm m f x).coeff_eq_zero hd).symm

/-- The truncation of `mvTaylorSeries f x` in total degree below `k + 1` is the Taylor polynomial
`∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f x`. -/
theorem truncTotal_mvTaylorSeries (f : (σ → 𝕜) → 𝕜) (x : σ → 𝕜) (k : ℕ) :
    MvPowerSeries.truncTotal (k + 1) (mvTaylorSeries f x) =
      ∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f x := by
  apply MvPolynomial.coe_injective
  rw [MvPowerSeries.truncTotal_eq_sum]
  simp_rw [homogeneousComponent_mvTaylorSeries]
  exact (map_sum (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial σ 𝕜 →+* MvPowerSeries σ 𝕜)
    (fun m ↦ mvTaylorTerm m f x) (Finset.range (k + 1))).symm

/-- The constant coefficient of `mvTaylorSeries f x` is `f x`. -/
@[simp]
theorem constantCoeff_mvTaylorSeries (f : (σ → 𝕜) → 𝕜) (x : σ → 𝕜) :
    MvPowerSeries.constantCoeff (mvTaylorSeries f x) = f x := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mvTaylorSeries,
    map_zero Finsupp.degree, mvTaylorTerm_zero, MvPolynomial.coeff_zero_C]

/-- The Taylor series depends only on the germ: if `f = g` near `x`, then
`mvTaylorSeries f x = mvTaylorSeries g x`. -/
theorem mvTaylorSeries_congr {f g : (σ → 𝕜) → 𝕜} {x : σ → 𝕜} (h : f =ᶠ[𝓝 x] g) :
    mvTaylorSeries f x = mvTaylorSeries g x := by
  ext d
  rw [coeff_mvTaylorSeries, coeff_mvTaylorSeries, mvTaylorTerm_congr h]

/-- The Taylor series of a constant function `fun _ ↦ c` is the constant power series `C c`. -/
@[simp]
theorem mvTaylorSeries_const (c : 𝕜) (x : σ → 𝕜) :
    mvTaylorSeries (fun _ ↦ c) x = MvPowerSeries.C c := by
  classical
  ext d
  rw [coeff_mvTaylorSeries, mvTaylorTerm_const, MvPowerSeries.coeff_C]
  by_cases hd : d = 0
  · subst hd
    simp
  · have hdeg : d.degree ≠ 0 := fun h ↦ hd ((Finsupp.degree_eq_zero_iff d).mp h)
    simp [hd, hdeg]

/-- Over a complete field, the Taylor series of the coordinate function `fun y ↦ y i` at `x` is
`C (x i) + X i`. -/
theorem mvTaylorSeries_apply_coord [CompleteSpace 𝕜] (x : σ → 𝕜) (i : σ) :
    mvTaylorSeries (fun y : σ → 𝕜 ↦ y i) x = MvPowerSeries.C (x i) + MvPowerSeries.X i := by
  classical
  ext d
  rw [coeff_mvTaylorSeries, mvTaylorTerm_apply_coord, map_add, MvPowerSeries.coeff_C,
    MvPowerSeries.coeff_X]
  have hne : Finsupp.single i 1 ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  by_cases hd0 : d = 0
  · subst hd0
    simp [Ne.symm hne]
  · have hdeg0 : d.degree ≠ 0 := fun h ↦ hd0 ((Finsupp.degree_eq_zero_iff d).mp h)
    by_cases hdi : d = Finsupp.single i 1
    · subst hdi
      simp [MvPolynomial.coeff_X, hne]
    · by_cases h1 : d.degree = 1
      · simp [h1, hd0, hdi, MvPolynomial.coeff_X, Ne.symm hdi]
      · simp [hdeg0, h1, hd0, hdi]

/-- For `f` and `g` smooth at `x`, `mvTaylorSeries (f + g) x = mvTaylorSeries f x +
mvTaylorSeries g x`. -/
theorem mvTaylorSeries_add {f g : (σ → 𝕜) → 𝕜} {x : σ → 𝕜} (hf : ContDiffAt 𝕜 ∞ f x)
    (hg : ContDiffAt 𝕜 ∞ g x) :
    mvTaylorSeries (f + g) x = mvTaylorSeries f x + mvTaylorSeries g x := by
  ext d
  rw [coeff_mvTaylorSeries, map_add, coeff_mvTaylorSeries, coeff_mvTaylorSeries,
    mvTaylorTerm_add (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top))]
  rfl

/-- Over a complete field of characteristic zero, for `f` and `g` analytic at `x`,
`mvTaylorSeries (f * g) x = mvTaylorSeries f x * mvTaylorSeries g x`. -/
theorem mvTaylorSeries_mul [CompleteSpace 𝕜] [CharZero 𝕜] {f g : (σ → 𝕜) → 𝕜} {x : σ → 𝕜}
    (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x) :
    mvTaylorSeries (f * g) x = mvTaylorSeries f x * mvTaylorSeries g x := by
  classical
  ext d
  rw [coeff_mvTaylorSeries, mvTaylorTerm_mul hf hg, MvPolynomial.coeff_sum,
    MvPowerSeries.coeff_mul]
  simp_rw [MvPolynomial.coeff_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpd : p.1.degree + p.2.degree = d.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hp]
  rw [Finset.sum_eq_single p.1.degree]
  · rw [coeff_mvTaylorSeries, coeff_mvTaylorSeries, show d.degree - p.1.degree = p.2.degree by
      omega]
  · intro i _ hi
    rw [(isHomogeneous_mvTaylorTerm i f x).coeff_eq_zero (Ne.symm hi), zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Let `f` have the power series `p` on the ball of radius `r` around `x`, over a complete field
of characteristic zero. For `v` in the ball of radius `r` around `0`, the values of the Taylor terms
at `v` sum to `f (x + v)`. -/
theorem HasFPowerSeriesOnBall.hasSum_eval_mvTaylorTerm [CompleteSpace 𝕜] [CharZero 𝕜]
    {f : (σ → 𝕜) → 𝕜} {x : σ → 𝕜} {p : FormalMultilinearSeries 𝕜 (σ → 𝕜) 𝕜} {r : ENNReal}
    (hp : HasFPowerSeriesOnBall f p x r) {v : σ → 𝕜} (hv : v ∈ Metric.eball 0 r) :
    HasSum (fun m ↦ MvPolynomial.eval v (mvTaylorTerm m f x)) (f (x + v)) := by
  simpa only [eval_mvTaylorTerm, smul_eq_mul] using hp.hasSum_iteratedFDeriv hv

end Taylor

/-! ### Algebras of analytic functions -/

section Subalgebra

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] (E : Type*) [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] (A : Type*) [NormedRing A] [NormedAlgebra 𝕜 A]

/-- The `𝕜`-subalgebra of the functions `E → A` that are analytic at `x`. -/
def analyticAtSubalgebra (x : E) : Subalgebra 𝕜 (E → A) where
  carrier := {f | AnalyticAt 𝕜 f x}
  mul_mem' hf hg := hf.mul hg
  one_mem' := analyticAt_const
  add_mem' hf hg := hf.add hg
  zero_mem' := analyticAt_const
  algebraMap_mem' _ := analyticAt_const

variable {𝕜 E A}

/-- `f ∈ analyticAtSubalgebra 𝕜 E A x ↔ AnalyticAt 𝕜 f x`. -/
@[simp]
theorem mem_analyticAtSubalgebra {x : E} {f : E → A} :
    f ∈ analyticAtSubalgebra 𝕜 E A x ↔ AnalyticAt 𝕜 f x := Iff.rfl

end Subalgebra

section AlgHom

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
  {σ : Type*} [Fintype σ]

/-- Over a complete field of characteristic zero, the Taylor series at `x` as an algebra map
`analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x →ₐ[𝕜] MvPowerSeries σ 𝕜`, sending `f` to
`mvTaylorSeries f x`. -/
def mvTaylorSeriesAlgHom (x : σ → 𝕜) :
    analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x →ₐ[𝕜] MvPowerSeries σ 𝕜 where
  toFun f := mvTaylorSeries f x
  map_one' := mvTaylorSeries_const 1 x
  map_mul' f g := mvTaylorSeries_mul f.2 g.2
  map_zero' := (mvTaylorSeries_const 0 x).trans (map_zero _)
  map_add' f g := mvTaylorSeries_add (f.2.contDiffAt.of_le le_top) (g.2.contDiffAt.of_le le_top)
  commutes' c := mvTaylorSeries_const c x

/-- `mvTaylorSeriesAlgHom x f = mvTaylorSeries f x`. -/
@[simp]
theorem mvTaylorSeriesAlgHom_apply (x : σ → 𝕜) (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x) :
    mvTaylorSeriesAlgHom x f = mvTaylorSeries f x := rfl

end AlgHom
