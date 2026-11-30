/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PedigreeSiteRate
import Mathlib.Probability.UniformOn

/-! # Tests for pedigree-based per-site mutation rates -/

open Domains.Biology.StatisticalGenetics.PedigreeSiteRate MeasureTheory ProbabilityTheory

noncomputable section

namespace DomainsTest.Biology.StatisticalGenetics.PedigreeSiteRate

private def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private def quarter : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
private def sensitivity (site : Bool) : unitInterval := if site then half else 1

-- Three surveyed positions, two callable, and different pass probabilities within the mask.
example : effectiveExposure ({0, 1, 2} : Finset ℕ) (fun s => if s = 0 then 1 else
    if s = 1 then half else 0) = 3 := by
  norm_num [effectiveExposure_eq_two_mul_sum, half]

-- Each equiprobable outcome mutates exactly one transmitted copy at both sites. The first
-- site is always called. On the second, one of the two mutation outcomes passes for each
-- copy, but *both* nonmutation outcomes also produce (false) calls on that copy.
private def mutations (copy : Fin 2) : Finset (Fin 4) := if copy = 0 then {0, 1} else {2, 3}

private def calls (i : Bool × Fin 2) : Finset (Fin 4) :=
  if !i.1 then Finset.univ else if i.2 = 0 then {0, 2, 3} else {0, 1, 2}

private def trio : Observation Bool (Fin 4) where
  mutation i := mutations i.2
  called i := calls i
  measurable_mutation _ := Finset.measurableSet _
  measurable_called _ := Finset.measurableSet _

private abbrev law := uniformOn (Set.univ : Set (Fin 4))

private lemma mass (e : Finset (Fin 4)) : law.real e = (e.card : ℝ) / 4 := by
  simp [law, measureReal_def, uniformOn_univ, ENNReal.toReal_div]

private lemma calibrated (i : Bool × Fin 2) :
    (law[|trio.mutation i]).real (trio.called i) = sensitivity i.1 := by
  change (law[|((mutations i.2 : Finset _) : Set (Fin 4))]).real (calls i) = _
  rw [measureReal_def, cond_apply (Finset.measurableSet _) law, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← Finset.coe_inter, ← measureReal_def, ← measureReal_def, mass, mass]
  obtain ⟨s, c⟩ := i
  cases s <;> fin_cases c <;> norm_num [mutations, calls, sensitivity, half, Finset.inter_comm]

-- The conditional pass probabilities are 1 and 1/2, whereas the marginal call probabilities
-- are 1 and 3/4. Independence between copies or between sites would be false in this model.
example : ∫ ω, (trio.trueDetections Finset.univ ω : ℝ) ∂law = 3 / 2 := by
  rw [trio.integral_trueDetections law Finset.univ half sensitivity ?_ fun i _ _ => calibrated i]
  · norm_num [effectiveExposure_eq_two_mul_sum, Fintype.sum_bool, sensitivity, half]
  · rintro ⟨s, c⟩ _
    change law.real (mutations c) = _
    rw [mass]
    fin_cases c <;> norm_num [mutations, half]

-- At outcome 0 every copy is called, including the two unmutated copies. Only two count.
example : (∀ i, (0 : Fin 4) ∈ trio.called i) ∧ trio.trueDetections Finset.univ 0 = 2 := by
  constructor
  · rintro ⟨s, c⟩
    cases s <;> fin_cases c <;> norm_num [trio, calls]
  · classical
    unfold Observation.trueDetections Observation.candidates
    convert (show ((Finset.univ : Finset Bool) ×ˢ ({0} : Finset (Fin 2))).card = 2 by simp) using 2
    ext i
    obtain ⟨s, c⟩ := i
    cases s <;> fin_cases c <;> norm_num [trio, mutations, calls]

-- Both copies at a surveyed site mutate, but neither is called. The exact correction applies
-- with no nonemptiness proof; the ratio in its hypothesis is the conventional zero, not data.
example : let missed : Observation Unit Unit :=
      ⟨fun _ => Set.univ, fun _ => ∅, fun _ => .univ, fun _ => .empty⟩
    (missed.candidates {()} ()).card * (1 - ((0 : unitInterval) : ℝ)) =
      missed.trueDetections {()} () := by
  intro missed
  apply missed.correctedCount_of_exactFDR
  simp [Observation.candidates, missed]

-- A null mutation event needs no conditional calibration, even with a perfect detector supplied.
example : let allFalse : Observation Bool (Fin 4) :=
      ⟨fun _ => ∅, fun _ => Set.univ, fun _ => .empty, fun _ => .univ⟩
    ∫ ω, (allFalse.trueDetections Finset.univ ω : ℝ) ∂law = 0 := by
  intro obs
  rw [obs.integral_trueDetections law Finset.univ 0 (fun _ => 1) (fun _ _ => by simp [obs])
    (fun _ _ h => (h rfl).elim)]
  simp

-- The aggregate residual loss is 1/4, not an extra correction to the site-wise exposure.
example : (residualFNR Finset.univ sensitivity : ℝ) = 1 / 4 := by
  norm_num [residualFNR, Fintype.sum_bool, sensitivity, half]

-- An empty callable mask has a conventional mean of zero even if every site would be missed.
example : (residualFNR (∅ : Finset Bool) (fun _ => 0) : ℝ) = 0 := by
  simp [residualFNR]

-- An empty mask inside a nonempty survey gives zero exposure if all surveyed sites have zero pass.
example (pass : Bool → unitInterval) (h : ∀ s, pass s = 0) :
    effectiveExposure Finset.univ pass = 0 := by
  simpa using effectiveExposure_eq_callable (Finset.empty_subset (Finset.univ : Finset Bool))
    pass (fun s _ _ => h s)

example : estimate 2 quarter Finset.univ sensitivity = some (1 / 2) := by
  norm_num [estimate, effectiveExposure_eq_two_mul_sum, Fintype.sum_bool,
    sensitivity, half, quarter]

-- A zero numerator is an estimated zero on positive exposure, but not on zero exposure.
example : estimate 0 quarter Finset.univ sensitivity = some 0 := by
  norm_num [estimate, effectiveExposure_eq_two_mul_sum, Fintype.sum_bool, sensitivity, half]

example : estimate 2 1 Finset.univ sensitivity = some 0 := by
  norm_num [estimate, effectiveExposure_eq_two_mul_sum, Fintype.sum_bool, sensitivity, half]

example : estimate 2 0 (∅ : Finset Bool) sensitivity = none := by
  simp [estimate, effectiveExposure_eq_two_mul_sum]

example : estimate 0 0 (Finset.univ : Finset Bool) (fun _ => 0) = none := by
  simp [estimate, effectiveExposure_eq_two_mul_sum]

-- A caller with no sensitivity data gets no estimate, even with the same zero count that
-- gives a defined zero above when sensitivities are known.
example : (none : Option (Bool → unitInterval)).bind (estimate 0 quarter Finset.univ) = none := rfl

-- Two distinct inherited sites have the same boundary measurement. Both fail the open band
-- and both pass the closed band. The panel is not compressed to its set of distinct balances.
private def balance (s : ℕ) : unitInterval := if s = 1 then half else quarter

example : (panelFailureFraction {0, 1, 2} balance (Set.Ioo quarter 1)).map Subtype.val =
    some (2 / 3 : ℝ) := by
  have hq : quarter < half := by change (1 / 4 : ℝ) < 1 / 2; norm_num
  have hh : half < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  norm_num [panelFailureFraction, balance, Set.mem_Ioo, Finset.filter_insert,
    Finset.filter_singleton, hq, not_le.mpr hh]

example : (panelFailureFraction {0, 1, 2} balance (Set.Icc quarter 1)).map Subtype.val =
    some (0 : ℝ) := by
  have hq : quarter ≤ half := by change (1 / 4 : ℝ) ≤ 1 / 2; norm_num
  norm_num [panelFailureFraction, balance, Set.mem_Icc, Finset.filter_insert,
    Finset.filter_singleton, hq, not_lt.mpr (show quarter ≤ 1 from quarter.2.2),
    not_lt.mpr (show half ≤ 1 from half.2.2)]

example : panelFailureFraction ∅ balance Set.univ = none := by simp [panelFailureFraction]

end DomainsTest.Biology.StatisticalGenetics.PedigreeSiteRate
