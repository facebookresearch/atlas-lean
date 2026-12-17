/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Probability.BrownianQuadraticVariation

/-! # A Gaussian observation whose square has a different conditional mean and affine fit -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Probability.AffineMinimumMeanSquareError

local notation "γ" => (gaussianReal 0 1)

private theorem integrable_standard_pow (n : ℕ) : Integrable (fun y : ℝ => y ^ n) γ :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id)
    (by simp [integrableExpSet_id_gaussianReal]) n

private theorem integral_standard_sq : (∫ y : ℝ, y ^ 2 ∂γ) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
  simpa using h

private theorem integral_standard_cube : (∫ y : ℝ, y ^ 3 ∂γ) = 0 := by
  have hmap : γ.map (fun y : ℝ => -y) = γ := by
    rw [gaussianReal_map_neg, neg_zero]
  have h : (∫ y : ℝ, y ^ 3 ∂γ) = ∫ y : ℝ, (-y) ^ 3 ∂γ := calc
    _ = ∫ y : ℝ, y ^ 3 ∂(γ.map fun y : ℝ => -y) := by rw [hmap]
    _ = _ := integral_map measurable_neg.aemeasurable
      (by fun_prop : Continuous fun y : ℝ => y ^ 3).aestronglyMeasurable
  have hneg : (fun y : ℝ => (-y) ^ 3) = fun y => -(y ^ 3) := by
    funext y
    ring
  rw [hneg, integral_neg] at h
  linarith

private theorem affineSquareRisk (a b : ℝ) :
    (∫ y : ℝ, (y ^ 2 - (a * y + b)) ^ 2 ∂γ) = 2 + a ^ 2 + (b - 1) ^ 2 := by
  let f4 : ℝ → ℝ := fun y => y ^ 4
  let f3 : ℝ → ℝ := fun y => (-2 * a) * y ^ 3
  let f2 : ℝ → ℝ := fun y => (a ^ 2 - 2 * b) * y ^ 2
  let f1 : ℝ → ℝ := fun y => (2 * a * b) * y
  let f0 : ℝ → ℝ := fun _ => b ^ 2
  have h4 : Integrable f4 γ := integrable_standard_pow 4
  have h3 : Integrable f3 γ := (integrable_standard_pow 3).const_mul _
  have h2 : Integrable f2 γ := (integrable_standard_pow 2).const_mul _
  have h1 : Integrable f1 γ := by
    simpa [f1] using (integrable_standard_pow 1).const_mul (2 * a * b)
  have h0 : Integrable f0 γ := integrable_const _
  have hpoly : (fun y : ℝ => (y ^ 2 - (a * y + b)) ^ 2) = f4 + f3 + f2 + f1 + f0 := by
    funext y
    dsimp only [Pi.add_apply, f4, f3, f2, f1, f0]
    ring
  rw [hpoly, integral_add' (((h4.add h3).add h2).add h1) h0,
    integral_add' ((h4.add h3).add h2) h1, integral_add' (h4.add h3) h2,
    integral_add' h4 h3]
  simp only [f4, f3, f2, f1, f0, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_pow_four_gaussianReal, integral_standard_cube, integral_standard_sq,
    integral_id_gaussianReal, NNReal.coe_one]
  ring

/-- On `ℝ` with the standard Gaussian law, let `Y(y) = y` be the observation and let
`X(y) = Y(y)²` be the target. For all real slopes `a` and intercepts `b`,
$\mathbb{E}[(X - (aY + b))^2] = 2 + a^2 + (b - 1)^2$. The risk equals `2` exactly when
`(a, b) = (0, 1)`, so the unique best affine predictor is the constant `1`. The conditional
expectation $\mathbb{E}[X \mid \sigma(Y)]$ equals `X` almost surely, and `X` is not almost
surely equal to `1`.

Anderson and Moore, *Optimal Filtering*, §5.2, Theorems 2.1–2.2, give the affine estimator
formula and its agreement with the conditional mean in the jointly Gaussian case:
<https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF#page=103>. The Gaussian-square
counterexample is derived in part 4 of the Blueprint article on affine MMSE. -/
public theorem gaussianSquareAffineCounterexample :
    let μ := gaussianReal 0 1
    let Y : ℝ → ℝ := id
    let X : ℝ → ℝ := fun y => y ^ 2
    (∀ a b : ℝ, (∫ y, (X y - (a * Y y + b)) ^ 2 ∂μ) = 2 + a ^ 2 + (b - 1) ^ 2) ∧
    (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ] X) ∧
    ¬ (X =ᵐ[μ] fun _ => (1 : ℝ)) := by
  refine ⟨affineSquareRisk, ?_, ?_⟩
  · change condExp (MeasurableSpace.comap (id : ℝ → ℝ) inferInstance) γ
      (fun y : ℝ => y ^ 2) =ᵐ[γ] fun y => y ^ 2
    simp only [MeasurableSpace.comap_id]
    rw [condExp_of_stronglyMeasurable (m := (inferInstance : MeasurableSpace ℝ))
      (m₀ := inferInstance) (μ := γ) le_rfl
      (by fun_prop : Continuous fun y : ℝ => y ^ 2).stronglyMeasurable
      (integrable_standard_pow 2)]
  · intro h
    have hz : (fun y : ℝ => (y ^ 2 - ((0 : ℝ) * y + 1)) ^ 2) =ᵐ[γ]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [h] with y hy
      change y ^ 2 = 1 at hy
      simp [hy]
    have he := integral_congr_ae hz
    rw [affineSquareRisk 0 1, integral_zero] at he
    norm_num at he

end WantedExt.Probability.AffineMinimumMeanSquareError
