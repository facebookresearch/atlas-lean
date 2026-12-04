/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Analytic.MvTaylorSeries
meta import Mathlib.Tactic.NormNum

/-!
# Tests for Taylor series of analytic functions of several variables

Over `ℝ`, the examples compute the Taylor terms and series of the coordinate functions, the
degree-`2` Taylor term `X 0 * X 1` of `y ↦ y 0 * y 1` (through the product formula), check that a
function modified away from the base point has the same Taylor series although it differs from the
original function, that the Taylor terms of a coordinate function sum to its values, and the
Taylor series algebra map on a product. The diagonal polynomial of a multilinear map is checked over
an arbitrary commutative semiring.
-/

open MvPolynomial

namespace MathlibExtTest.Analysis.Analytic.MvTaylorSeries

section Diagonal

variable {R σ : Type*} [CommSemiring R] [Fintype σ] {m : ℕ} (L : (Fin m → σ → R) →ₘₗ[R] R)

example (v : σ → R) : eval v L.diagonalMvPolynomial = L fun _ ↦ v :=
  L.eval_diagonalMvPolynomial v

example : L.diagonalMvPolynomial.IsHomogeneous m := L.isHomogeneous_diagonalMvPolynomial

end Diagonal

/-- The coordinate function `y ↦ y i`, analytic everywhere, over any nontrivially normed field. -/
theorem analyticAt_coord' {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ] (i : σ)
    (x : σ → 𝕜) : AnalyticAt 𝕜 (fun y : σ → 𝕜 ↦ y i) x :=
  (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ ↦ 𝕜) i).analyticAt x

/-- The coordinate function `y ↦ y i`, analytic everywhere. -/
theorem analyticAt_coord {σ : Type*} [Fintype σ] (i : σ) (x : σ → ℝ) :
    AnalyticAt ℝ (fun y : σ → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i).analyticAt x

/-- Along a line, the derivatives of an analytic function are its diagonal iterated derivatives;
for `y ↦ y 0 * y 1` the second derivative of `t ↦ (x 0 + t * v 0) * (x 1 + t * v 1)` at `0` is
`D² f x (v, v)`. -/
example {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (x v : Fin 2 → 𝕜) :
    iteratedDeriv 2 (fun t : 𝕜 ↦ (x + t • v) 0 * (x + t • v) 1) 0 =
      iteratedFDeriv 𝕜 2 ((fun y : Fin 2 → 𝕜 ↦ y 0) * fun y ↦ y 1) x fun _ ↦ v :=
  ((analyticAt_coord' 0 x).mul (analyticAt_coord' 1 x)).iteratedDeriv_comp_add_smul v 2

example {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    {f g : (Fin 2 → 𝕜) → 𝕜} {x : Fin 2 → 𝕜} (hf : AnalyticAt 𝕜 f x) (hg : AnalyticAt 𝕜 g x)
    (v : Fin 2 → 𝕜) (m : ℕ) :
    (m.factorial : 𝕜)⁻¹ * iteratedFDeriv 𝕜 m (f * g) x (fun _ ↦ v) =
      ∑ i ∈ Finset.range (m + 1), ((i.factorial : 𝕜)⁻¹ * iteratedFDeriv 𝕜 i f x fun _ ↦ v) *
        (((m - i).factorial : 𝕜)⁻¹ * iteratedFDeriv 𝕜 (m - i) g x fun _ ↦ v) :=
  hf.iteratedFDeriv_mul_diagonal hg v m

variable (x : Fin 2 → ℝ)

example (m : ℕ) (c : ℝ) :
    mvTaylorTerm m (fun _ : Fin 2 → ℝ ↦ c) x = if m = 0 then C c else 0 :=
  mvTaylorTerm_const m c x

example (f g : (Fin 2 → ℝ) → ℝ) (m : ℕ) (hf : ContDiffAt ℝ m f x) (hg : ContDiffAt ℝ m g x) :
    mvTaylorTerm m (f + g) x = mvTaylorTerm m f x + mvTaylorTerm m g x :=
  mvTaylorTerm_add hf hg

example (f : (Fin 2 → ℝ) → ℝ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (mvTaylorSeries f x) = (mvTaylorTerm d.degree f x).coeff d :=
  coeff_mvTaylorSeries f x d

example : mvTaylorTerm 0 (fun y : Fin 2 → ℝ ↦ y 0) x = C (x 0) := by
  rw [mvTaylorTerm_apply_coord]
  simp

example : mvTaylorTerm 1 (fun y : Fin 2 → ℝ ↦ y 0) x = X 0 := by
  rw [mvTaylorTerm_apply_coord]
  norm_num

example : mvTaylorTerm 2 (fun y : Fin 2 → ℝ ↦ y 0) x = 0 := by
  rw [mvTaylorTerm_apply_coord]
  norm_num

/-- The degree-`2` Taylor term of `y ↦ y 0 * y 1` is the mixed monomial `X 0 * X 1`. -/
theorem mvTaylorTerm_two_mul :
    mvTaylorTerm 2 ((fun y : Fin 2 → ℝ ↦ y 0) * fun y ↦ y 1) x = X 0 * X 1 := by
  rw [mvTaylorTerm_mul (analyticAt_coord 0 x) (analyticAt_coord 1 x), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mvTaylorTerm_apply_coord]
  norm_num

/-- Consequently `(2 !)⁻¹ * D² (y ↦ y 0 * y 1) x (v, v) = v 0 * v 1`. -/
example (v : Fin 2 → ℝ) : ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ *
    iteratedFDeriv ℝ 2 ((fun y : Fin 2 → ℝ ↦ y 0) * fun y ↦ y 1) x (fun _ ↦ v) = v 0 * v 1 := by
  rw [← eval_mvTaylorTerm, mvTaylorTerm_two_mul]
  simp

/-- The Taylor series of `y ↦ y 0 * y 1` is `(C (x 0) + X 0) * (C (x 1) + X 1)`. -/
example : mvTaylorSeries ((fun y : Fin 2 → ℝ ↦ y 0) * fun y ↦ y 1) x =
    (MvPowerSeries.C (x 0) + MvPowerSeries.X 0) * (MvPowerSeries.C (x 1) + MvPowerSeries.X 1) := by
  rw [mvTaylorSeries_mul (analyticAt_coord 0 x) (analyticAt_coord 1 x),
    mvTaylorSeries_apply_coord, mvTaylorSeries_apply_coord]

example (c : ℝ) : mvTaylorSeries (fun _ : Fin 2 → ℝ ↦ c) x = MvPowerSeries.C c :=
  mvTaylorSeries_const c x

example (f : (Fin 2 → ℝ) → ℝ) : MvPowerSeries.constantCoeff (mvTaylorSeries f x) = f x :=
  constantCoeff_mvTaylorSeries f x

example (f : (Fin 2 → ℝ) → ℝ) (k : ℕ) : MvPowerSeries.truncTotal (k + 1) (mvTaylorSeries f x) =
    ∑ m ∈ Finset.range (k + 1), mvTaylorTerm m f x :=
  truncTotal_mvTaylorSeries f x k

example (f : (Fin 2 → ℝ) → ℝ) (m : ℕ) :
    MvPowerSeries.homogeneousComponent m (mvTaylorSeries f x) = (mvTaylorTerm m f x : _) :=
  homogeneousComponent_mvTaylorSeries f x m

example (f g : (Fin 2 → ℝ) → ℝ) (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x)
    (hg : ContDiffAt ℝ (⊤ : ℕ∞) g x) :
    mvTaylorSeries (f + g) x = mvTaylorSeries f x + mvTaylorSeries g x :=
  mvTaylorSeries_add hf hg

/-- A function changed away from the origin: `0` on the unit ball and `1` outside it. -/
noncomputable def bump (y : Fin 2 → ℝ) : ℝ := if ‖y‖ < 1 then 0 else 1

theorem bump_eventuallyEq : bump =ᶠ[nhds 0] fun _ ↦ 0 := by
  filter_upwards [Metric.ball_mem_nhds (0 : Fin 2 → ℝ) one_pos] with y hy
  rw [Metric.mem_ball, dist_zero_right] at hy
  simp [bump, hy]

/-- `bump` is not the zero function, but its Taylor series at `0` is that of `0`. -/
example : bump ≠ (fun _ ↦ 0) ∧ mvTaylorSeries bump 0 = MvPowerSeries.C 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := congrFun h (fun _ ↦ 1)
    simp [bump] at h1
  · rw [mvTaylorSeries_congr bump_eventuallyEq, mvTaylorSeries_const]

example (m : ℕ) : mvTaylorTerm m bump 0 = mvTaylorTerm m (fun _ ↦ 0) 0 :=
  mvTaylorTerm_congr bump_eventuallyEq m

/-- Over a complete field of characteristic zero, the Taylor terms of the coordinate function
`y ↦ y 0` at `x` sum to `x 0 + v 0`, for every `v`. -/
example {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]
    (x v : Fin 2 → 𝕜) :
    HasSum (fun m ↦ eval v (mvTaylorTerm m (ContinuousLinearMap.proj (R := 𝕜)
      (φ := fun _ : Fin 2 ↦ 𝕜) 0) x)) (x 0 + v 0) :=
  ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin 2 ↦ 𝕜) 0).hasFPowerSeriesOnBall x
    |>.hasSum_eval_mvTaylorTerm (v := v) (by simp))

/-- The Taylor series algebra map on the product of two coordinate functions. -/
example : mvTaylorSeriesAlgHom x
    (⟨fun y ↦ y 0, analyticAt_coord 0 x⟩ * ⟨fun y ↦ y 1, analyticAt_coord 1 x⟩) =
      (MvPowerSeries.C (x 0) + MvPowerSeries.X 0) *
        (MvPowerSeries.C (x 1) + MvPowerSeries.X 1) := by
  rw [map_mul, mvTaylorSeriesAlgHom_apply, mvTaylorSeriesAlgHom_apply,
    mvTaylorSeries_apply_coord, mvTaylorSeries_apply_coord]

example (f : (Fin 2 → ℝ) → ℝ) : f ∈ analyticAtSubalgebra ℝ (Fin 2 → ℝ) ℝ x ↔ AnalyticAt ℝ f x :=
  mem_analyticAtSubalgebra

end MathlibExtTest.Analysis.Analytic.MvTaylorSeries
