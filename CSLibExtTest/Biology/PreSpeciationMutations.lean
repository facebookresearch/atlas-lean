/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Biology.PreSpeciationMutations
import Mathlib.Tactic.NormNum

/-!
# Tests for expected pre-speciation mutations

The seven singleton classes and ambiguous score-one and score-two motifs exercise the
labeling multiplicities and expected pre-speciation changes. The score-three case also
checks that every allowed set is a singleton.
-/

namespace CSLibExtTest.Biology.PreSpeciationMutations

open WantedExt.Biology.PreSpeciationMutationsWanted
open Cslib.Bioinformatics.Phylogenetics.Parsimony

private lemma singleton_case (a b c d : Nucleotide) (k : MotifClass)
    (hk : motifClass ![a, b, c, d] = k) :
    mutationScore {a} {b} {c} {d} = classScore k ∧
      (optimalLabelings {a} {b} {c} {d}).card = classLabelingCount k ∧
      expectedBefore {a} {b} {c} {d} = classExpectedBefore k := by
  have h := (expectedPreSpeciationMutations {a} {b} {c} {d}
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)
    (Finset.singleton_nonempty _) (Finset.singleton_nonempty _)).2.2.2.1 ![a, b, c, d]
  simp only [hk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

example : mutationScore {0} {0} {0} {0} = 0 ∧
    (optimalLabelings {0} {0} {0} {0}).card = 1 ∧ expectedBefore {0} {0} {0} {0} = 0 := by
  exact singleton_case 0 0 0 0 .aaaa (by decide)

example : mutationScore {0} {0} {0} {3} = 1 ∧
    (optimalLabelings {0} {0} {0} {3}).card = 1 ∧ expectedBefore {0} {0} {0} {3} = 0 := by
  exact singleton_case 0 0 0 3 .aaat (by decide)

example : mutationScore {0} {3} {3} {0} = 2 ∧
    (optimalLabelings {0} {3} {3} {0}).card = 2 ∧ expectedBefore {0} {3} {3} {0} = 0 := by
  exact singleton_case 0 3 3 0 .atta (by decide)

example : mutationScore {1} {0} {0} {3} = 2 ∧
    (optimalLabelings {1} {0} {0} {3}).card = 1 ∧ expectedBefore {1} {0} {0} {3} = 0 := by
  exact singleton_case 1 0 0 3 .caat (by decide)

example : mutationScore {3} {0} {3} {0} = 1 ∧
    (optimalLabelings {3} {0} {3} {0}).card = 2 ∧ expectedBefore {3} {0} {3} {0} = 1 := by
  exact singleton_case 3 0 3 0 .tata (by decide)

example : mutationScore {0} {1} {0} {3} = 2 ∧
    (optimalLabelings {0} {1} {0} {3}).card = 5 ∧ expectedBefore {0} {1} {0} {3} = 4 / 5 := by
  exact singleton_case 0 1 0 3 .acat (by decide)

example : mutationScore {0} {1} {3} {2} = 3 ∧
    (optimalLabelings {0} {1} {3} {2}).card = 12 ∧ expectedBefore {0} {1} {3} {2} = 2 / 3 := by
  exact singleton_case 0 1 3 2 .actg (by decide)

example : expectedBefore {0} {1} {0} {0, 1} = 2 / 3 := by
  have h := (expectedPreSpeciationMutations {0} {1} {0} {0, 1}
    (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1 (by decide)
  have ht : motifCount {0} {1} {0} {0, 1} .tata = 1 := by decide +kernel
  have ha : motifCount {0} {1} {0} {0, 1} .aaat = 1 := by decide +kernel
  norm_num [ht, ha] at h
  exact h

example : expectedBefore {0} {0, 1} {2} {1, 2} = 4 / 9 := by
  have h := (expectedPreSpeciationMutations {0} {0, 1} {2} {1, 2}
    (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.1 (by decide)
  have hc : motifCount {0} {0, 1} {2} {1, 2} .acat = 1 := by decide +kernel
  have ht : motifCount {0} {0, 1} {2} {1, 2} .atta = 1 := by decide +kernel
  have ha : motifCount {0} {0, 1} {2} {1, 2} .caat = 2 := by decide +kernel
  norm_num [hc, ht, ha] at h
  exact h

example : expectedBefore {0} {1} {3} {2} = 2 / 3 ∧
    ({0} : Finset Nucleotide).card = 1 ∧ ({1} : Finset Nucleotide).card = 1 ∧
    ({3} : Finset Nucleotide).card = 1 ∧ ({2} : Finset Nucleotide).card = 1 := by
  exact (expectedPreSpeciationMutations {0} {1} {3} {2}
    (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2 (by decide)

example : (optimalLabelings {0} {0, 1} {2} {1, 2}).Nonempty ∧
    (∀ z : CompleteLabeling, Allowed {0} {0, 1} {2} {1, 2} z →
      (2 : WithTop ℕ) ≤ edgeCost fTree z.1 z.2) ∧
    expectedAfter {0} {0, 1} {2} {1, 2} =
      (∑ z ∈ optimalLabelings {0} {0, 1} {2} {1, 2}, (afterMutations z : ℚ)) /
        (optimalLabelings {0} {0, 1} {2} {1, 2}).card := by
  have h := expectedPreSpeciationMutations {0} {0, 1} {2} {1, 2}
    (by decide) (by decide) (by decide) (by decide)
  have hs : mutationScore {0} {0, 1} {2} {1, 2} = 2 := by decide
  refine ⟨h.1, ?_, ?_⟩
  · simpa only [hs, Nat.cast_ofNat] using h.2.1
  · exact h.2.2.1

example : ∀ z ∈ optimalLabelings {0} {3} {3} {0}, beforeMutations z = 0 := by
  have h := (expectedPreSpeciationMutations {0} {3} {3} {0}
    (by decide) (by decide) (by decide) (by decide)).2.2.2.1 ![0, 3, 3, 0]
  have hz : classExpectedBefore (motifClass ![0, 3, 3, 0]) = 0 := by decide
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h.2.2.2.2 hz

end CSLibExtTest.Biology.PreSpeciationMutations
