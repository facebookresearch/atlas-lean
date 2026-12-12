/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Dynamics.UpstreamExpressionNoise
import Batteries.Tactic.Lint
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Probability.Distributions.PoissonKernel

/-! Non-vacuity tests for the positive-turnover model and the frozen-count boundary. -/

open MeasureTheory ProbabilityTheory Filter Real Set Biology.GeneExpression
open scoped Topology NNReal

private theorem constantLimit (r : ℝ≥0) :
    IsUpstreamCountLimit (Measure.dirac ()) (fun _ _ => r) 1 (poissonMeasure r) := by
  let q := immigrationDeathLaw r 1 0
  refine ⟨inferInstance, fun N _ => q N, fun _ _ => aestronglyMeasurable_const, ?_, ?_⟩
  · apply ae_of_all
    intro _ N
    have hq := isImmigrationDeathForward_immigrationDeathLaw (by norm_num : (1 : ℝ) ≠ 0) r 0
    have h := UpstreamEvolution.hold
      (UpstreamEvolution.empty (F := fun _ => r) (G := 1) (a := -(N : ℝ)))
      (c := 0) (r := r) (neg_nonpos.2 (Nat.cast_nonneg _)) (fun _ _ => rfl) q
      (funext hq.initial) (fun t n ht => by
        have hn := immigrationDeathLaw_nonneg r.coe_nonneg (by norm_num : (0 : ℝ) < 1) ht 0
        rw [abs_of_nonneg (hn n)]
        exact le_hasSum (hasSum_immigrationDeathLaw r 1 0 t) n (fun i _ => hn i))
      hq.hasDerivWithinAt
    simpa [q] using h
  · intro n
    simpa [q, poissonMeasure_real_singleton, Function.comp_def] using
      (tendsto_immigrationDeathLaw (by norm_num : (0 : ℝ) < 1) r 0 n).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))

-- The improper integral agrees with the constant input, including at zero input.
example (r : ℝ≥0) : pastIntensity (fun _ => r) 1 = r := by
  simp [pastIntensity, integral_const_mul, integral_exp_Iic_zero]

-- Apply the headline theorem, not the Poisson variance formula, to a positive-mean limit.
example : Var[(Nat.cast : ℕ → ℝ); poissonMeasure 2] / (∫ n : ℕ, (n : ℝ) ∂poissonMeasure 2) = 1 := by
  have hi : IntegrableOn (fun s : ℝ => (2 : ℝ≥0) * exp (1 * s)) (Iic 0) := by
    change Integrable (fun s : ℝ => (2 : ℝ) * exp (1 * s)) (volume.restrict (Iic 0))
    simpa only [one_mul] using (integrableOn_exp_Iic 0).const_mul (2 : ℝ)
  have hpos : 0 < ∫ n : ℕ, (n : ℝ) ∂poissonMeasure 2 := by
    rw [integral_natCast_poissonMeasure]
    norm_num
  have h := (constantLimit 2).varianceToMean zero_lt_one (ae_of_all _ (fun _ => hi))
    (memLp_const _) hpos
  exact h.2.2.2.mpr ⟨_, ae_of_all _ (fun _ => rfl)⟩

-- With no turnover the counterexample has a strictly positive denominator.
example : (∫ n : ℕ, (n : ℝ) ∂Measure.dirac 1) > 0 ∧
    Var[(Nat.cast : ℕ → ℝ); Measure.dirac 1] / (∫ n : ℕ, (n : ℝ) ∂Measure.dirac 1) < 1 := by
  obtain ⟨_, hm, hv⟩ := frozenCount_counterexample
  exact ⟨by linarith, by linarith⟩

-- Taking the real mass of an infinite atom would give zero, but such a measure cannot be a law.
open scoped ENNReal in
example : ¬ IsUpstreamCountLimit (Measure.dirac ()) (fun _ _ => 0) 1
    (Measure.dirac (0 : ℕ) + (⊤ : ℝ≥0∞) • Measure.dirac 1) := by
  intro h
  have ht := h.1.measure_univ
  simp [add_apply, smul_apply] at ht

#print axioms ancestralRates_autonomous
#print axioms UpstreamEvolution.poisson
#print axioms tendsto_poisson_of_upstreamEvolution
#print axioms isUpstreamCountLimit_of_stationaryCohorts
#print axioms IsUpstreamCountLimit.mixedPoisson
#print axioms IsUpstreamCountLimit.varianceToMean
#print axioms frozenCount_counterexample

#lint only unusedArguments in Domains.Biology.Dynamics.UpstreamExpressionNoise
