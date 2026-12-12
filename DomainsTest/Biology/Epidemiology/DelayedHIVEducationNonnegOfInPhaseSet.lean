/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests for nonnegativity of the delayed HIV/AIDS model

The tests derive phase-set invariance without assuming forward nonnegativity and verify
the sign of the delayed infected component in both the initial history and forward time.
Concrete examples use a strictly positive equilibrium with zero delay and delay two, and a
disease-free trajectory with nonconstant susceptible population and delay two.

## References

* D. Denu, S. Ngoma and R. B. Salako, "Analysis of a time-delayed HIV/AIDS epidemic model with
  education campaigns", arXiv:2101.05925v2 (2021), Section 2, "Positivity and uniform boundedness
  of solution".
-/

open Set Domains.Biology.Epidemiology.DelayedHIVEducation
open Domains.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet

namespace DomainsTest.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet

private theorem phase_invariant (p : Params) (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I) (h0 : p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I)
    {t : ℝ} (ht : 0 ≤ t) :
    p.InPhaseSet (S₀ t) (S₁ t) (S₂ t) (Z t) (fun θ => I (t + θ)) :=
  hx.inPhaseSet hp (nonneg_of_inPhaseSet p hp hx h0) h0 ht

private theorem delayed_nonneg (p : Params) (hp : p.Admissible) {S₀ S₁ S₂ Z I : ℝ → ℝ}
    (hx : p.IsSolution S₀ S₁ S₂ Z I) (h0 : p.InPhaseSet (S₀ 0) (S₁ 0) (S₂ 0) (Z 0) I)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ I (t - p.u) := by
  by_cases htu : 0 ≤ t - p.u
  · exact (nonneg_of_inPhaseSet p hp hx h0 (t - p.u) htu).2.2.2.2
  · exact h0.2.2.2.2.1 (t - p.u)
      ⟨by simpa using sub_le_sub_right ht p.u, le_of_not_ge htu⟩

private def parameters (u : ℝ) : Params where
  B := 5
  μ := 1
  d := 1
  q := 1
  η := 1
  γ₀ := 1
  γ₁ := 1
  γ₂ := 1
  β₀ := 1
  β₁ := 1
  β₂ := 1
  u := u

private theorem admissible (u : ℝ) (hu : 0 ≤ u) : (parameters u).Admissible := by
  constructor <;> norm_num [parameters]
  exact hu

private theorem solution (u : ℝ) : (parameters u).IsSolution
    (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => 1) (fun _ => 1) := by
  apply ((parameters u).isSolution_const_iff 1 (1 / 2) (1 / 2) 1 1).mpr
  norm_num [Params.IsEquilibrium, Params.γ, parameters]

private theorem initial (u : ℝ) : (parameters u).InPhaseSet 1 (1 / 2) (1 / 2) 1
    (fun _ => 1) := by
  norm_num [Params.InPhaseSet, parameters]

private theorem disease_free_solution (u : ℝ) : (parameters u).IsSolution
    (fun t => 5 - 4 * Real.exp (-t)) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) := by
  refine ⟨?_, continuous_const, continuous_const, continuous_const, continuous_const,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.sub
      (continuous_const.mul (Real.continuous_exp.comp continuous_id.neg))
  · intro t _
    have h := (((hasDerivAt_id t).neg.exp).const_mul 4).const_sub 5
    simpa [parameters] using h.hasDerivWithinAt (s := Ici t)
  · intro t _
    simpa [parameters] using (hasDerivWithinAt_const t (Ici t) (0 : ℝ))
  · intro t _
    simpa [parameters] using (hasDerivWithinAt_const t (Ici t) (0 : ℝ))
  · intro t _
    simpa [parameters] using (hasDerivWithinAt_const t (Ici t) (0 : ℝ))
  · intro t _
    simpa [parameters] using (hasDerivWithinAt_const t (Ici t) (0 : ℝ))

private theorem disease_free_initial (u : ℝ) : (parameters u).InPhaseSet
    (5 - 4 * Real.exp (-0)) 0 0 0 (fun _ => 0) := by
  norm_num [Params.InPhaseSet, parameters]

example (t : ℝ) (ht : 0 ≤ t) : 0 ≤ 5 - 4 * Real.exp (-t) :=
  (nonneg_of_inPhaseSet (parameters 2) (admissible 2 (by norm_num))
    (disease_free_solution 2) (disease_free_initial 2) t ht).1

example : (parameters 0).InPhaseSet 1 (1 / 2) (1 / 2) 1 (fun _ => 1) :=
  phase_invariant (parameters 0) (admissible 0 (by norm_num)) (solution 0) (initial 0)
    (t := 3) (by norm_num)

example : (parameters 2).InPhaseSet 1 (1 / 2) (1 / 2) 1 (fun _ => 1) :=
  phase_invariant (parameters 2) (admissible 2 (by norm_num)) (solution 2) (initial 2)
    (t := 3) (by norm_num)

example : 0 ≤ (fun _ : ℝ => (1 : ℝ)) (1 - (parameters 2).u) :=
  delayed_nonneg (parameters 2) (admissible 2 (by norm_num)) (solution 2) (initial 2)
    (t := 1) (by norm_num)

example : 0 ≤ (fun _ : ℝ => (1 : ℝ)) (3 - (parameters 2).u) :=
  delayed_nonneg (parameters 2) (admissible 2 (by norm_num)) (solution 2) (initial 2)
    (t := 3) (by norm_num)

end DomainsTest.Biology.Epidemiology.DelayedHIVEducationNonnegOfInPhaseSet
