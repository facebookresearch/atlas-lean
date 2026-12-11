/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Covariance and reciprocal symmetry for random polynomial zero densities
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace RandomPolynomial

/-- On a decidable index type the equicorrelation matrix has ones on its diagonal and `r` at
all other entries. It is a correlation matrix in particular when `0 ≤ r ≤ 1`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, §3.1, (10) before binomial weighting. -/
def equicorrelationMatrix (ι : Type*) [DecidableEq ι] (r : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else r

/-- For a decidable index type and `0 ≤ r ≤ 1`, the equicorrelation matrix is positive
semidefinite, including at `r = 1`. At that endpoint it is singular on finite index types
with at least two indices; the one-by-one matrix is still the identity.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, (10)–(11); matrix positivity derived here. -/
theorem equicorrelationMatrix_posSemidef (ι : Type*) [DecidableEq ι] {r : ℝ}
    (hr : r ∈ Icc 0 1) : (equicorrelationMatrix ι r).PosSemidef := by
  let u : ι → ℝ := fun _ ↦ 1
  have h : equicorrelationMatrix ι r =
      (1 - r) • (1 : Matrix ι ι ℝ) + r • Matrix.vecMulVec u (star u) := by
    ext i j
    by_cases hij : i = j <;>
      simp [equicorrelationMatrix, Matrix.vecMulVec, u, hij]
  rw [h]
  exact (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hr.2)).add
    ((Matrix.posSemidef_vecMulVec_self_star u).smul hr.1)

/-- For a finite family of square-integrable real variables with unit diagonal covariance and
common off-diagonal covariance `r`, the covariance of two weighted sums with real weights `u,v`
is `(1-r) ∑ uᵢvᵢ + r (∑ uᵢ)(∑ vᵢ)`. Gaussianity and centering are not needed.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, (10)–(11); weighted-sum form derived here. -/
theorem covariance_weighted_sum_of_equicorrelated {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {r : ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hcov : ∀ i j, cov[X i, X j; μ] = if i = j then 1 else r)
    (u v : ι → ℝ) :
    cov[fun ω ↦ ∑ i, u i * X i ω, fun ω ↦ ∑ j, v j * X j ω; μ] =
      (1 - r) * ∑ i, u i * v i + r * (∑ i, u i) * ∑ j, v j := by
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hX i).const_mul _) (fun j ↦ (hX j).const_mul _)]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcov]
  have h (i j : ι) : u i * (v j * (if i = j then 1 else r)) =
      (if i = j then (1 - r) * (u i * v i) else 0) + r * u i * v j := by
    split_ifs with hij
    · subst j
      ring
    · ring
  simp_rw [h, Finset.sum_add_distrib]
  simp [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- The Edelman–Kostlan expression associated to a real kernel `K` at `t` is
`√(∂ₓ∂ᵧ log K(x,y) | x=y=t) / π`. This is a deterministic expression; identifying it as an
expected zero density requires a Gaussian zero-count theorem. Lean takes `Real.log 0 = 0` and
`Real.log x = Real.log |x|` for negative `x`; `deriv` is zero where the corresponding derivative
does not exist, and `Real.sqrt` is zero on negative inputs. Outside the hypotheses of a zero-count
theorem a totalized zero does not by itself signify that there are no expected zeros.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Lemma 3.1, (9). -/
noncomputable def edelmanKostlanDensity (K : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (deriv (fun x ↦ deriv (fun y ↦ Real.log (K x y)) t) t) / Real.pi

private theorem deriv_comp_inv_at (g : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (fun z : ℝ ↦ g z⁻¹) x = deriv g x⁻¹ * (-(x ^ 2)⁻¹) := by
  by_cases h : DifferentiableAt ℝ g x⁻¹
  · exact (h.hasDerivAt.comp x (hasDerivAt_inv hx)).deriv
  · have h' : ¬ DifferentiableAt ℝ (fun z : ℝ ↦ g z⁻¹) x := by
      intro hg
      apply h
      have hgg : DifferentiableAt ℝ (fun z : ℝ ↦ g z⁻¹) (x⁻¹)⁻¹ := by simpa using hg
      simpa [Function.comp_def] using
        (hgg.comp (x⁻¹) (hasDerivAt_inv (inv_ne_zero hx)).differentiableAt)
    rw [deriv_zero_of_not_differentiableAt h', deriv_zero_of_not_differentiableAt h, zero_mul]

/-- If `K` is positive on the positive quadrant, differentiable in its second variable there,
and `K(x,y) = xⁿ yⁿ K(1/x,1/y)` there for a natural `n`, its Edelman–Kostlan expression
satisfies `f(1/t) = t² f(t)` for every `t > 0`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Theorem 3.2(1); kernel form derived here. -/
theorem edelmanKostlanDensity_inv {K : ℝ → ℝ → ℝ} {n : ℕ}
    (hpos : ∀ x > 0, ∀ y > 0, 0 < K x y)
    (hdiff : ∀ x > 0, ∀ y > 0, DifferentiableAt ℝ (K x) y)
    (hK : ∀ x > 0, ∀ y > 0, K x y = x ^ n * y ^ n * K x⁻¹ y⁻¹)
    {t : ℝ} (ht : 0 < t) : edelmanKostlanDensity K t⁻¹ = t ^ 2 * edelmanKostlanDensity K t := by
  let L := fun x y ↦ Real.log (K x y)
  have hL (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      L x y = n * Real.log x + n * Real.log y + L x⁻¹ y⁻¹ := by
    dsimp [L]
    rw [hK x hx y hy, Real.log_mul (by positivity) (hpos _ (inv_pos.mpr hx) _
      (inv_pos.mpr hy)).ne', Real.log_mul (pow_ne_zero _ hx.ne') (pow_ne_zero _ hy.ne'),
      Real.log_pow, Real.log_pow]
  have hy (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : deriv (L x) y =
      n * y⁻¹ + deriv (L x⁻¹) y⁻¹ * (-(y ^ 2)⁻¹) := by
    have he : L x =ᶠ[𝓝 y] fun z ↦ n * Real.log x + n * Real.log z + L x⁻¹ z⁻¹ :=
      (lt_mem_nhds hy).mono fun z hz ↦ hL x z hx hz
    have hd : DifferentiableAt ℝ (L x⁻¹) y⁻¹ := (hdiff _ (inv_pos.mpr hx) _
      (inv_pos.mpr hy)).log (hpos _ (inv_pos.mpr hx) _ (inv_pos.mpr hy)).ne'
    have hp := ((Real.hasDerivAt_log hy.ne').const_mul (n : ℝ)).const_add (n * Real.log x)
    rw [he.deriv_eq]
    exact (hp.add (hd.hasDerivAt.comp y (hasDerivAt_inv hy.ne'))).deriv
  have he : (fun x ↦ deriv (L x) t) =ᶠ[𝓝 t]
      fun x ↦ n * t⁻¹ + deriv (L x⁻¹) t⁻¹ * (-(t ^ 2)⁻¹) :=
    (lt_mem_nhds ht).mono fun x hx ↦ hy x t hx ht
  let a := deriv (fun x ↦ deriv (L x) t) t
  let b := deriv (fun x ↦ deriv (L x) t⁻¹) t⁻¹
  have hab : a = b * (-(t ^ 2)⁻¹) * (-(t ^ 2)⁻¹) := by
    dsimp only [a, b]
    rw [he.deriv_eq, deriv_const_add, deriv_mul_const_field,
      deriv_comp_inv_at (fun z ↦ deriv (L z) t⁻¹) ht.ne']
  have hba : b = (t ^ 2) ^ 2 * a := by rw [hab]; field_simp
  change Real.sqrt b / Real.pi = t ^ 2 * (Real.sqrt a / Real.pi)
  rw [hba, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _)]
  ring

/-- If a real function is integrable on `(0,1)` and satisfies `f(1/t) = t² f(t)` for all
positive `t`, it is integrable on `(0,∞)` and its integral is twice its integral on `(0,1)`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Theorem 3.2(2), (16)–(17). -/
theorem integral_Ioi_eq_twice_of_reciprocal {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hinv : ∀ t > 0, f t⁻¹ = t ^ 2 * f t) :
    IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = 2 * ∫ t in Ioo 0 1, f t := by
  have hi : (fun x : ℝ ↦ x⁻¹) '' Ioo 0 1 = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
      exact (one_lt_inv₀ hy).mpr hy'
    · intro hx
      have h : 1 < x := hx
      exact ⟨x⁻¹, ⟨inv_pos.mpr (by linarith), (inv_lt_one₀ (by linarith)).mpr h⟩, inv_inv x⟩
  have hu : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by ext x; simp
  have he : EqOn (fun x : ℝ ↦ |(-(x ^ 2)⁻¹)| • f x⁻¹) f (Ioo 0 1) := by
    intro x hx
    change |(-(x ^ 2)⁻¹)| * f x⁻¹ = f x
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x ^ 2)⁻¹), hinv x hx.1]
    field_simp [hx.1.ne']
  have htail : (∫ t in Ioi 1, f t) = ∫ t in Ioo 0 1, f t := by
    rw [← hi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) inv_injective.injOn f]
    exact setIntegral_congr_fun measurableSet_Ioo he
  have hd : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.2 fun _ hx hy ↦ (not_lt_of_ge hx.2) hy
  have hleft : IntegrableOn f (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).2 hf
  have hright : IntegrableOn f (Ioi 1) := by
    rw [← hi, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun x hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt) inv_injective.injOn f]
    exact (integrableOn_congr_fun he measurableSet_Ioo).mpr hf
  refine ⟨hu ▸ hleft.union hright, ?_⟩
  rw [← hu, setIntegral_union hd measurableSet_Ioi hleft hright,
    integral_Ioc_eq_integral_Ioo, htail, two_mul]

end RandomPolynomial
