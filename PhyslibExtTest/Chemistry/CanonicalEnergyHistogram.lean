/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.CanonicalEnergyHistogram
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for canonical energy histograms

Concrete instances of
`PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram`
with six microstates and label counts `2, 3, 1, 0` test the partition function,
positivity, label probabilities, mean energy, distinct energies, repeated energies,
empty labels and an absent energy.

Sources: David Tong, *Statistical Physics*,
[§1.3.1, equations (1.21)–(1.22)]
(https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSS1),
[§1.3.2, Energy and Fluctuations]
(https://www.damtp.cam.ac.uk/user/tong/statphys/statmechmatcheml/S1.html#SS3.SSS2), and
[A Comment on the Microcanonical vs Canonical Ensembles, following equation (1.31)]
(https://www.damtp.cam.ac.uk/user/tong/statphys/statmechhtml/S1.html#SS3.SSSx3).
-/

open scoped BigOperators

namespace PhyslibExtTest.Chemistry.CanonicalEnergyHistogram

private def label : Fin 6 → Fin 4 := ![0, 0, 1, 1, 1, 2]

private def distinctEnergy (j : Fin 4) : ℝ := j.val

private def repeatedEnergy : Fin 4 → ℝ := ![0, 1, 1, 2]

private lemma label_count (j : Fin 4) :
    (Finset.univ.filter fun x => label x = j).card = ![2, 3, 1, 0] j := by
  fin_cases j <;> decide

private lemma distinct_injective : Function.Injective distinctEnergy := by
  intro i j h
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at h
  exact_mod_cast h

example :
    Chemistry.FiniteEnsembles.partitionFunction (distinctEnergy ∘ label) 1 =
      2 + 3 * Real.exp (-1) + Real.exp (-2) := by
  have h := PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram
    4 (by decide) label distinctEnergy (distinctEnergy ∘ label) (fun _ => rfl) 1 (by norm_num)
  convert h.1 using 1; norm_num [label_count, distinctEnergy, Fin.sum_univ_succ, add_assoc]

example : 0 < Chemistry.FiniteEnsembles.partitionFunction (distinctEnergy ∘ label) 1 := by
  have h := PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram
    4 (by decide) label distinctEnergy (distinctEnergy ∘ label) (fun _ => rfl) 1 (by norm_num)
  exact h.2.1

example :
    (∑ x ∈ Finset.univ.filter (fun x => label x = 1),
      Chemistry.FiniteEnsembles.boltzmannProb (distinctEnergy ∘ label) 1 x) =
      3 * Real.exp (-1) /
        Chemistry.FiniteEnsembles.partitionFunction (distinctEnergy ∘ label) 1 := by
  have h := PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram
    4 (by decide) label distinctEnergy (distinctEnergy ∘ label) (fun _ => rfl) 1 (by norm_num)
  simpa [label_count, distinctEnergy] using h.2.2.1 (1 : Fin 4)

example :
    Chemistry.FiniteEnsembles.meanEnergy (distinctEnergy ∘ label) 1 =
      (3 * Real.exp (-1) + 2 * Real.exp (-2)) /
        Chemistry.FiniteEnsembles.partitionFunction (distinctEnergy ∘ label) 1 := by
  have h := PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram
    4 (by decide) label distinctEnergy (distinctEnergy ∘ label) (fun _ => rfl) 1 (by norm_num)
  convert h.2.2.2.1 using 1;
    norm_num [label_count, distinctEnergy, Fin.sum_univ_succ]

open scoped Classical in
example :
    (∑ x ∈ Finset.univ.filter (fun x => label x = 1),
      Chemistry.FiniteEnsembles.boltzmannProb (distinctEnergy ∘ label) 1 x) =
    ∑ x ∈ Finset.univ.filter (fun x => (distinctEnergy ∘ label) x = 1),
      Chemistry.FiniteEnsembles.boltzmannProb (distinctEnergy ∘ label) 1 x := by
  have h := PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram
    4 (by decide) label distinctEnergy (distinctEnergy ∘ label) (fun _ => rfl) 1 (by norm_num)
  simpa [distinctEnergy] using h.2.2.2.2.1 distinct_injective (1 : Fin 4)

open scoped Classical in
example :
    (∑ x ∈ Finset.univ.filter (fun x => (repeatedEnergy ∘ label) x = 1),
      Chemistry.FiniteEnsembles.boltzmannProb (repeatedEnergy ∘ label) 1 x) =
    (∑ x ∈ Finset.univ.filter (fun x => label x = 1),
      Chemistry.FiniteEnsembles.boltzmannProb (repeatedEnergy ∘ label) 1 x) +
    ∑ x ∈ Finset.univ.filter (fun x => label x = 2),
      Chemistry.FiniteEnsembles.boltzmannProb (repeatedEnergy ∘ label) 1 x := by
  have h := PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram
    4 (by decide) label repeatedEnergy (repeatedEnergy ∘ label) (fun _ => rfl) 1 (by norm_num)
  have hlabels : (Finset.univ.filter fun j : Fin 4 => repeatedEnergy j = 1) = {1, 2} := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    fin_cases j <;> norm_num [repeatedEnergy]
  simpa only [hlabels, Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2)] using
    h.2.2.2.2.2.1 1

example :
    (∑ x ∈ Finset.univ.filter (fun x => label x = 3),
      Chemistry.FiniteEnsembles.boltzmannProb (repeatedEnergy ∘ label) 1 x) = 0 := by
  have h := PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram
    4 (by decide) label repeatedEnergy (repeatedEnergy ∘ label) (fun _ => rfl) 1 (by norm_num)
  exact h.2.2.2.2.2.2 (3 : Fin 4) (by simpa using label_count (3 : Fin 4))

open scoped Classical in
example :
    (∑ x ∈ Finset.univ.filter (fun x => (repeatedEnergy ∘ label) x = 3),
      Chemistry.FiniteEnsembles.boltzmannProb (repeatedEnergy ∘ label) 1 x) = 0 := by
  have h := PhyslibExt.StatisticalMechanics.canonical_probabilities_from_energy_histogram
    4 (by decide) label repeatedEnergy (repeatedEnergy ∘ label) (fun _ => rfl) 1 (by norm_num)
  have hlabels : (Finset.univ.filter fun j : Fin 4 => repeatedEnergy j = 3) = ∅ := by
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    fin_cases j <;> norm_num [repeatedEnergy]
  simpa only [hlabels, Finset.sum_empty] using h.2.2.2.2.2.1 3

end PhyslibExtTest.Chemistry.CanonicalEnergyHistogram
