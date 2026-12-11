/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianTransitionBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Aggregation of Gaussian step-selection densities

Locations range over the real line. Variance is the square of the step standard deviation.
The affine case concerns signed densities on the full line: restriction and renormalization on
a half-line is a different model. For positive constant multiples of exponential weights, the
normalized transitions are probability densities.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace StepSelection

/-- Gaussian habitat normalizer: the expectation of the weight `w` at a Gaussian destination
with starting point `y` and variance `v`. At zero variance the Gaussian law is a point mass.

Sources: Schlägel and Lewis, *Robustness of movement models*, equation (14). -/
noncomputable def normalizer (w : ℝ → ℝ) (v : ℝ≥0) (y : ℝ) : ℝ :=
  ∫ z, w z ∂gaussianReal y v

/-- The real-line step-selection density with variance `v` is the Gaussian density times the
weight at the destination `x` divided by the Gaussian mean of the weight starting at `y`.
Real division returns zero for a zero normalizer. The formula need not be nonnegative for
signed weights; nonzero variance and a positive integrable weight give a probability density.

Sources: Schlägel and Lewis, *Robustness of movement models*, equation (14). -/
noncomputable def step (w : ℝ → ℝ) (v : ℝ≥0) (y x : ℝ) : ℝ :=
  gaussianPDFReal y v x * w x / normalizer w v y

/-- The density of `k + 1` successive transitions with density `p`: zero *additional* steps
means `p` itself, and each further step integrates over the previous location on the real line.

Sources: Schlägel and Lewis, *Robustness of movement models*, equation (26). -/
noncomputable def successive (p : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => p
  | k + 1 => fun y x => ∫ z, p z x * successive p k y z

private theorem pow_step {w : ℝ → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hw : ∀ᵐ z : ℝ, w z ≠ 0) {c : ℝ} (hc : c ≠ 0)
    (he : ∀ y, normalizer w v y = c * w y) (k : ℕ) (y x : ℝ) :
    successive (step w v) k y x =
      gaussianPDFReal y ((k + 1 : ℕ) * v) x * w x / (c ^ (k + 1) * w y) := by
  induction k generalizing y x with
  | zero => simp [successive, step, he]
  | succ k ih =>
    have hkv : ((k + 1 : ℕ) : ℝ≥0) * v ≠ 0 := mul_ne_zero (by positivity) hv
    have hvar : ((k + 1 : ℕ) : ℝ≥0) * v + v = ((k + 1 + 1 : ℕ) : ℝ≥0) * v := by
      push_cast
      ring
    rw [successive]
    calc
      _ = ∫ z, (gaussianPDFReal z v x * gaussianPDFReal y ((k + 1 : ℕ) * v) z) *
          (w x / (c ^ (k + 1 + 1) * w y)) := by
        apply integral_congr_ae
        filter_upwards [hw] with z hz
        rw [ih, step, he, pow_succ c (k + 1)]
        by_cases hy : w y = 0
        · simp [hy]
        · field_simp [hz, hy, hc]
          <;> ring
      _ = _ := by rw [integral_mul_const, integral_gaussianPDFReal_transition hkv hv, hvar]; ring

private theorem affine_normalizer (a b : ℝ) (v : ℝ≥0) (y : ℝ) :
    normalizer (fun x => a * x + b) v y = a * y + b := by
  have hi : Integrable (fun z : ℝ => z) (gaussianReal y v) :=
    (memLp_id_gaussianReal 1).integrable (by norm_num)
  simp [normalizer, integral_add (hi.const_mul a) (integrable_const b),
    integral_const_mul, integral_id_gaussianReal]

private theorem scale_sq (k : ℕ) (σ : ℝ≥0) :
    (NNReal.sqrt (k + 1) * σ) ^ 2 = ((k + 1 : ℕ) : ℝ≥0) * σ ^ 2 := by
  rw [mul_pow, NNReal.sq_sqrt, Nat.cast_add_one]

/-- Multiplying the step standard deviation by `√(k+1)` is injective, so this rescaling
loses no scale parameter; all habitat parameters are left unchanged.

Sources: Schlägel and Lewis, *Robustness of movement models*, Definition 1 and Theorem 2. -/
theorem rescale_injective (k : ℕ) :
    Function.Injective (fun σ : ℝ≥0 => NNReal.sqrt (k + 1) * σ) := by
  intro σ ρ h
  exact mul_left_cancel₀ (by positivity : NNReal.sqrt ((k : ℝ≥0) + 1) ≠ 0) h

/-- The full-line affine-weight kernel after `k+1` steps equals one step at standard deviation
`√(k+1) σ`, with both affine coefficients unchanged. The standard deviation `σ` is nonzero
and `a*y+b ≠ 0` at the starting point. Integration is over the entire real line; for a
nonconstant affine weight this is a signed-kernel identity, not half-line Markov closure.

Sources: Schlägel and Lewis, *Robustness of movement models*, Appendix A, equations (24)–(28);
the full-line signed interpretation is derived here. -/
theorem affine_aggregation (a b : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0) (k : ℕ) (y x : ℝ)
    (hy : a * y + b ≠ 0) :
    successive (step (fun z => a * z + b) (σ ^ 2)) k y x =
      step (fun z => a * z + b) ((NNReal.sqrt (k + 1) * σ) ^ 2) y x := by
  have hw : ∀ᵐ z : ℝ, a * z + b ≠ 0 := by
    by_cases ha : a = 0
    · simpa [ha] using (Filter.Eventually.of_forall (p := fun _ : ℝ => a * y + b ≠ 0)
          (f := ae volume) fun _ => hy)
    · filter_upwards [ae_ne (μ := (volume : Measure ℝ)) (-b / a)] with z hz h
      apply hz
      apply (eq_div_iff ha).2
      linarith only [h, mul_comm a z]
  rw [pow_step (w := fun z => a * z + b) (pow_ne_zero 2 hσ) hw one_ne_zero
    (fun t => by simpa using affine_normalizer a b (σ ^ 2) t), step, affine_normalizer, scale_sq]
  simp

private theorem exp_normalizer (C a b : ℝ) (v : ℝ≥0) (y : ℝ) :
    normalizer (fun z => C * Real.exp (a * z + b)) v y =
      Real.exp ((v : ℝ) * a ^ 2 / 2) * (C * Real.exp (a * y + b)) := by
  have hm := congrFun (mgf_fun_id_gaussianReal (μ := y) (v := v)) a
  change (∫ z, Real.exp (a * z) ∂gaussianReal y v) = _ at hm
  simp only [normalizer, Real.exp_add, integral_const_mul, integral_mul_const, hm]
  rw [Real.exp_add, mul_comm y a]
  ring

/-- The `k+1`-step exponential habitat-selection density is one step at standard deviation
`√(k+1) σ`, leaving the weight `C exp(a x+b)` unchanged. The scale `σ` and the prefactor `C`
are positive (`σ` is nonnegative and nonzero); there is no spatial restriction.

Sources: Schlägel and Lewis, *Robustness of movement models*, Theorem 2 and Appendix A,
equations (29)–(30), https://doi.org/10.1007/s00285-016-1005-5. -/
theorem exponential_aggregation {C : ℝ} (hC : 0 < C) (a b : ℝ) {σ : ℝ≥0} (hσ : σ ≠ 0)
    (k : ℕ) (y x : ℝ) :
    successive (step (fun z => C * Real.exp (a * z + b)) (σ ^ 2)) k y x =
      step (fun z => C * Real.exp (a * z + b)) ((NNReal.sqrt (k + 1) * σ) ^ 2) y x := by
  rw [pow_step (w := fun z => C * Real.exp (a * z + b)) (pow_ne_zero 2 hσ)
    (Filter.Eventually.of_forall fun _ => mul_ne_zero hC.ne' (Real.exp_ne_zero _))
    (Real.exp_ne_zero _) (exp_normalizer C a b (σ ^ 2)), step, scale_sq, exp_normalizer,
    ← Real.exp_nat_mul]
  push_cast
  congr 3 <;> ring

end StepSelection
