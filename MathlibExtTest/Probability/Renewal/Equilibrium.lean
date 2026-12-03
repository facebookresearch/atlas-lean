/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ExponentialMoments
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Renewal.Equilibrium
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Tactic.NormNum

/-! # Tests for the equilibrium renewal process

* A randomly shifted lattice: with interarrival times all equal to `1`, the equilibrium residual
  law is uniform on `[0, 1)`; the coordinates of a product space with these laws satisfy the
  hypotheses of `lintegral_count_of_hasLaw_equilibriumResidualMeasure`, and the expected number of
  points in `[0, t]` is `t`, for example `3` in `[0, 3]` and `1 / 2` in `[0, 1 / 2]`.
* Exponential interarrival times of rate `r`: the equilibrium residual law is the same exponential
  law, and the expected number of arrivals in `[0, t]` is `r t`, the mean of the Poisson count.
* Thinning: keeping each of `3` points with probability `1 / 2`, independently, keeps `3 / 2`
  points on average.
-/

set_option autoImplicit false

namespace MathlibExtTest.Probability.Renewal.Equilibrium

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### A randomly shifted lattice -/

-- The interarrival law concentrated at `1` has mean `1`.
private lemma lintegral_ofReal_dirac_one : ∫⁻ x, ENNReal.ofReal x ∂(Measure.dirac (1 : ℝ)) = 1 := by
  rw [lintegral_dirac]
  simp

private lemma dirac_one_Iio_zero : Measure.dirac (1 : ℝ) (Iio 0) = 0 := by
  simp

/-- The laws of the shifted lattice: the equilibrium residual law of the point mass at `1` for the
first point, and the point mass at `1` for the interarrival times. -/
noncomputable def latticeLaw : ℕ → Measure ℝ
  | 0 => equilibriumResidualMeasure (Measure.dirac 1)
  | _ + 1 => Measure.dirac 1

instance (n : ℕ) : IsProbabilityMeasure (latticeLaw n) := by
  cases n with
  | zero =>
    exact ⟨equilibriumResidualMeasure_univ dirac_one_Iio_zero
      (by rw [lintegral_ofReal_dirac_one]; norm_num)
      (by rw [lintegral_ofReal_dirac_one]; norm_num)⟩
  | succ n => exact Measure.dirac.isProbabilityMeasure

/-- The equilibrium residual law of the point mass at `1` is uniform on `[0, 1)`. -/
example (s : Set ℝ) (hs : MeasurableSet s) :
    equilibriumResidualMeasure (Measure.dirac (1 : ℝ)) s = volume (s ∩ Ico 0 1) := by
  rw [equilibriumResidualMeasure_eq_withDensity, lintegral_ofReal_dirac_one,
    withDensity_apply _ hs, Measure.restrict_restrict hs, ← lintegral_indicator_one
      (hs.inter measurableSet_Ico), ← lintegral_indicator (hs.inter measurableSet_Ici)]
  congr 1
  ext t
  by_cases hst : t ∈ s <;> by_cases ht0 : 0 ≤ t <;> by_cases ht1 : t < 1 <;>
    simp [indicator, hst, ht0, ht1, Measure.dirac_apply' _ measurableSet_Ioi]

/-- The points of the lattice shifted by the first coordinate. -/
def latticeTime (n : ℕ) (ω : ℕ → ℝ) : ℝ := ω n

/-- **Non-vacuity.** The coordinates of the product space satisfy the hypotheses of
`lintegral_count_of_hasLaw_equilibriumResidualMeasure` for the point mass at `1`, and the expected
number of points in `[0, t]` is `t`. -/
theorem lintegral_count_lattice (t : ℝ≥0) :
    ∫⁻ ω, (PoissonProcess.count latticeTime t ω : ℝ≥0∞) ∂Measure.infinitePi latticeLaw = t := by
  have hlaw (n : ℕ) : HasLaw (latticeTime n) (latticeLaw n) (Measure.infinitePi latticeLaw) :=
    (measurePreserving_eval_infinitePi latticeLaw n).hasLaw
  have hind : iIndepFun latticeTime (Measure.infinitePi latticeLaw) :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hlaw measurable_id.aemeasurable).2 HasLaw.id
  rw [lintegral_count_of_hasLaw_equilibriumResidualMeasure dirac_one_Iio_zero
    (by rw [lintegral_ofReal_dirac_one]; norm_num) (by rw [lintegral_ofReal_dirac_one]; norm_num)
    (hlaw 0) (fun n ↦ hlaw (n + 1)) hind t, lintegral_ofReal_dirac_one, div_one]

/-- The shifted lattice has `3` points in `[0, 3]` on average. -/
example : ∫⁻ ω, (PoissonProcess.count latticeTime 3 ω : ℝ≥0∞) ∂Measure.infinitePi latticeLaw = 3 :=
  by simpa using lintegral_count_lattice 3

/-- The shifted lattice has `1 / 2` point in `[0, 1 / 2]` on average. -/
example : ∫⁻ ω, (PoissonProcess.count latticeTime (1 / 2) ω : ℝ≥0∞)
    ∂Measure.infinitePi latticeLaw = 2⁻¹ := by
  rw [lintegral_count_lattice]
  simp

/-! ### Exponential interarrival times -/

/-- With i.i.d. exponential interarrival times of rate `r`, the first one included, the expected
number of arrivals in `[0, t]` is `r t`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℕ → Ω → ℝ} {r : ℝ}
    (hr : 0 < r) (hT : ∀ n, HasLaw (T n) (expMeasure r) P) (hind : iIndepFun T P) (t : ℝ≥0) :
    ∫⁻ ω, (PoissonProcess.count T t ω : ℝ≥0∞) ∂P = ENNReal.ofReal r * t := by
  have := isProbabilityMeasure_expMeasure hr
  have hm : ∫⁻ x, ENNReal.ofReal x ∂expMeasure r = ENNReal.ofReal r⁻¹ := by
    have hi : Integrable (fun x : ℝ ↦ x) (expMeasure r) := integrable_id_expMeasure hr
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_nonneg_gammaMeasure 1 r),
      integral_id_expMeasure hr]
  have hIio : expMeasure r (Iio 0) = 0 := by
    have h := ae_nonneg_gammaMeasure 1 r
    rw [ae_iff] at h
    simp only [not_le] at h
    exact h
  have h0 : HasLaw (T 0) (equilibriumResidualMeasure (expMeasure r)) P := by
    rw [equilibriumResidualMeasure_expMeasure hr]
    exact hT 0
  rw [lintegral_count_of_hasLaw_equilibriumResidualMeasure hIio (by rw [hm]; simpa using hr)
    (by rw [hm]; simp) h0 (fun n ↦ hT (n + 1)) hind t, hm, ENNReal.ofReal_inv_of_pos hr,
    div_eq_mul_inv, inv_inv, mul_comm]

/-! ### Thinning -/

/-- Fair coins, as coordinates of a product space. -/
def coin (i : ℕ) (ω : ℕ → Bool) : Bool := ω i

/-- Keeping each of `3` points independently with probability `1 / 2` keeps `3 / 2` points on
average. -/
example (t : ℝ≥0) :
    ∫⁻ ω, (PoissonProcess.thinning (fun _ _ ↦ 3) coin t ω : ℝ≥0∞)
      ∂Measure.infinitePi (fun _ : ℕ ↦ (uniformOn univ : Measure Bool)) = 2⁻¹ * 3 := by
  set P := Measure.infinitePi fun _ : ℕ ↦ (uniformOn univ : Measure Bool)
  have hcoin (i : ℕ) : P {ω | coin i ω = true} = 2⁻¹ := by
    have hlaw : HasLaw (coin i) (uniformOn univ) P :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (uniformOn univ : Measure Bool)) i).hasLaw
    rw [hlaw.measure_eq (p := fun b ↦ b = true) (measurableSet_singleton true), uniformOn_univ]
    simp
  rw [PoissonProcess.lintegral_thinning (N := fun _ _ ↦ 3) (B := coin) aemeasurable_const
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hcoin fun i ↦ indepFun_const_left _ _]
  simp

end MathlibExtTest.Probability.Renewal.Equilibrium
