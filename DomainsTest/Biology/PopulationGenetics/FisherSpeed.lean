/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.FisherSpeed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Checks for the Fisher speed of Lotka–Volterra replicators

Exponential growth `P_i(s) = exp (r_i s)` at constant rates solves the Lotka–Volterra equations
with the constant fitness `f_i = r_i`, so the hypotheses of the two theorems are satisfiable.
Along it the mean fitness grows at the rate of the variance in fitness, the squared Fisher speed
equals that variance, and so does the second derivative of the relative information. -/

namespace DomainsTest.Biology.PopulationGenetics.FisherSpeed

open MeasureTheory InformationTheory Domains.Biology.PopulationGenetics.FisherSpeed
open MathlibExt.Biology.Demography.LifeTable (populationShare)
open MathlibExt.Biology.PopulationGenetics.Selection (meanFitness fitnessVariance)

private theorem hasDerivAt_exp_mul (r : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s => Real.exp (r i * s)) (r i * Real.exp (r i * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (r i)).exp

/-- Along exponential growth, the mean fitness has derivative equal to the variance in fitness. -/
example (r : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s => meanFitness (populationShare fun i => Real.exp (r i * s)) r)
      (fitnessVariance (populationShare fun i => Real.exp (r i * t)) r) t :=
  (replicator_partialChange (fun _ => r) (fun s i => Real.exp (r i * s)) t
    (fun _ => Real.exp_pos _) (hasDerivAt_exp_mul r t)).2.2.2.2.2 fun _ _ => rfl

/-- Along exponential growth, the squared Fisher speed is the variance in fitness. -/
example (r : Fin 2 → ℝ) (t : ℝ) :
    ∑ i, deriv (fun s => populationShare (fun j => Real.exp (r j * s)) i) t ^ 2 /
        populationShare (fun j => Real.exp (r j * t)) i =
      fitnessVariance (populationShare fun i => Real.exp (r i * t)) r :=
  (fisherSpeed_sq_eq_fitnessVariance (ι := Fin 2)).1 (fun _ => r)
    (fun s i => Real.exp (r i * s)) t (fun _ => Real.exp_pos _) (hasDerivAt_exp_mul r t)
    |>.2.2.2

/-- Along exponential growth, the relative information to the frequencies at `t₀` has second
derivative equal to the variance in fitness at `t₀`. -/
example (r : Fin 2 → ℝ) (t₀ : ℝ) :
    HasDerivAt (deriv fun s => (klDiv
        (Measure.count.withDensity fun i =>
          ENNReal.ofReal (populationShare (fun j => Real.exp (r j * s)) i))
        (Measure.count.withDensity fun i =>
          ENNReal.ofReal (populationShare (fun j => Real.exp (r j * t₀)) i))).toReal)
      (fitnessVariance (populationShare fun i => Real.exp (r i * t₀)) r) t₀ :=
  ((fisherSpeed_sq_eq_fitnessVariance (ι := Fin 2)).2.1 (fun _ => r)
    (fun s i => Real.exp (r i * s)) t₀ (fun _ => continuousOn_const)
    (Filter.Eventually.of_forall fun t => ⟨fun _ => Real.exp_pos _, hasDerivAt_exp_mul r t⟩)
    ).2.2.2.2

end DomainsTest.Biology.PopulationGenetics.FisherSpeed
