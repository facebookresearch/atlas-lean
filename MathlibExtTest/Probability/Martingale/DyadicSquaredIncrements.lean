/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.DyadicSquaredIncrements
import MathlibExt.Probability.BrownianQuadraticVariation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for the dyadic squared-increment estimate -/

open MeasureTheory Filter Finset
open scoped ENNReal NNReal
open MathlibExt.Probability.Martingale
open WantedExt.Probability.DyadicSquaredIncrementsSecondMoment

namespace MathlibExtTest.Probability.Martingale.DyadicSquaredIncrements

-- An explicit grid test, independent of the martingale assumption. The final interval has
-- length 1 / 4, not 1 / 2. Randomizing the slope makes the integral test the fourth power.
private def path (t : ℝ≥0) (b : Bool) : ℝ := if b then 2 * (t : ℝ) else t

private lemma clipped (b : Bool) :
    dyadicQuadVar path (3 / 4) 1 b = if b then 5 / 4 else 5 / 16 := by
  have ceiling : ⌈((3 / 4 : ℝ≥0) : ℝ) * 2 ^ 1⌉₊ = 2 := by
    apply (Nat.ceil_eq_iff (by decide)).mpr
    norm_num
  unfold dyadicQuadVar
  rw [ceiling]
  have lo : ¬(3 / 4 : ℝ≥0) ≤ 1 / 2 := by norm_num [← NNReal.coe_le_coe]
  have hi : (3 / 4 : ℝ≥0) ≤ 1 := by norm_num [← NNReal.coe_le_coe]
  cases b <;> norm_num [sum_range_succ, path, min_def, lo, hi]

private noncomputable abbrev coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

example : ∫ b, (dyadicQuadVar path (3 / 4) 1 b) ^ 2 ∂coin = 425 / 512 := by
  simp_rw [clipped]
  rw [integral_smul_measure, integral_add_measure]
  · norm_num [integral_dirac, ENNReal.toReal_inv]
  · exact Integrable.of_finite
  · exact Integrable.of_finite

-- An independent stochastic check of the clipped endpoint. For a Brownian path on a
-- single mesh cell of length T, the second moment of the sum equals 3T², not 3.
-- Brownian motion is not uniformly bounded; this checks the finite sum, not that hypothesis.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B μ) {T : ℝ≥0} (hT : 0 < T) (h₁ : T ≤ 1) :
    ∫ w, (dyadicQuadVar B T 0 w) ^ 2 ∂μ = 3 * (T : ℝ) ^ 2 := by
  have hc : ⌈(T : ℝ) * 2 ^ 0⌉₊ = 1 := by
    apply (Nat.ceil_eq_iff (by decide)).mpr
    simpa using And.intro (show (0 : ℝ) < T from hT) (show (T : ℝ) ≤ 1 from h₁)
  calc
    _ = ∫ w, (B T w) ^ 4 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hB.eval_zero_ae_eq_zero] with w hw
      rw [dyadicQuadVar, hc]
      simp only [sum_range_one, Nat.cast_zero, zero_add, pow_zero, div_one,
        min_eq_left h₁, _root_.min_zero, hw, sub_zero]
      ring
    _ = ∫ x : ℝ, x ^ 4 ∂ProbabilityTheory.gaussianReal 0 T :=
      (hB.hasLaw_eval T).integral_comp (f := fun x => x ^ 4) (by fun_prop)
    _ = _ := ProbabilityTheory.integral_pow_four_gaussianReal T

-- A consequence for an arbitrary bounded continuous martingale: the probability of a
-- large mesh sum decreases at least quadratically in the threshold, uniformly in the mesh.
example {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M ℱ μ)
    (hc : ℱ.IsComplete μ) (hr : ℱ.IsRightContinuous) (hcont : ∀ w, Continuous fun t => M t w)
    (hz : ∀ᵐ w ∂μ, M 0 w = 0) {K : ℝ} (hK : 0 < K) (hb : ∀ᵐ w ∂μ, ∀ t, |M t w| ≤ K)
    (T : ℝ≥0) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    μ.real {w | a ≤ dyadicQuadVar M T n w} ≤ 48 * K ^ 4 / a ^ 2 := by
  let Q := dyadicQuadVar M T n
  have mi (t : ℝ≥0) : MemLp (M t) ∞ μ :=
    MemLp.of_bound (hM.integrable _).aestronglyMeasurable K (hb.mono fun w hw => hw t)
  have qi : MemLp Q ∞ μ := by
    apply memLp_finsetSum
    intro j _
    have d := (mi (min T (((j : ℝ≥0) + 1) / 2 ^ n))).sub (mi (min T ((j : ℝ≥0) / 2 ^ n)))
    simpa only [sq, Pi.sub_apply] using (d.fun_mul d : MemLp _ ∞ μ)
  have qi₂ : Integrable (fun w => Q w ^ 2) μ := by
    simpa only [sq] using ((qi.fun_mul qi : MemLp _ ∞ μ).integrable (by simp))
  have incl : {w | a ≤ Q w} ⊆ {w | a ^ 2 ≤ Q w ^ 2} :=
    fun _ h => pow_le_pow_left₀ ha.le h 2
  apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono incl) (sq_nonneg a)).trans
    ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => sq_nonneg (Q w)) qi₂ _).trans
      (Martingale.dyadic_squared_increments_second_moment_le K T n hM hc hr hcont hz hK hb))

end MathlibExtTest.Probability.Martingale.DyadicSquaredIncrements
