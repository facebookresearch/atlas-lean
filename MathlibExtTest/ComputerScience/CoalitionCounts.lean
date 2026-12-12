/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.CoalitionCounts

/-!
# Tests for coalition counts

The specification is applied to the tables for weights `(2, 1, 1)` and to
weights `(2, 0, 1, 1)`, covering equal-weight multiplicity, zero weights,
unique bins, size and weight bounds, total counts, and both directions of attainability.

Sources: Staudacher et al., *Computing power indices for weighted voting games
via dynamic programming*, Operations Research and Decisions 31(2) (2021), §3,
Theorem 2 (p. 129) and proof of Theorem 4 (p. 132),
https://real.mtak.hu/138847/1/157620-20published.pdf;
T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices
of weighted majority games*, Journal of the Operations Research Society of
Japan 43(1) (2000), §2 (p. 72) and §5.2 (pp. 78–79),
https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf.
-/

open scoped BigOperators
open CoalitionCounts

namespace MathlibExtTest.ComputerScience.CoalitionCounts

private abbrev w : Fin 3 → ℕ := fun j => if j = 0 then 2 else 1

private def z : Fin 4 → ℕ := fun j => if j = 0 then 2 else if j = 1 then 0 else 1

example : coalitionCount w 0 0 0 = 1 ∧ coalitionCount w 0 1 1 = 2 ∧
    coalitionCount w 0 2 2 = 1 ∧ coalitionCount w 0 2 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (coalitionCount_spec.2 0 0).1
  · simpa using (coalitionCount_spec.2 1 1).1
  · simpa using (coalitionCount_spec.2 2 2).1
  · simpa using (coalitionCount_spec.2 2 1).1

example : coalitionCount w 1 0 0 = 1 ∧ coalitionCount w 1 1 1 = 1 ∧
    coalitionCount w 1 2 1 = 1 ∧ coalitionCount w 1 3 2 = 1 ∧
    coalitionCount w 1 2 2 = 0 ∧ coalitionCount w 2 3 2 = 1 ∧
    coalitionCount w 2 2 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using (coalitionCount_spec.2 0 0).2.1
  · simpa using (coalitionCount_spec.2 1 1).2.1
  · simpa using (coalitionCount_spec.2 2 1).2.1
  · simpa using (coalitionCount_spec.2 3 2).2.1
  · simpa using (coalitionCount_spec.2 2 2).2.1
  · calc
      coalitionCount w 2 3 2 = coalitionCount w 1 3 2 :=
        (coalitionCount_spec.2 3 2).2.2
      _ = 1 := by simpa using (coalitionCount_spec.2 3 2).2.1
  · calc
      coalitionCount w 2 2 2 = coalitionCount w 1 2 2 :=
        (coalitionCount_spec.2 2 2).2.2
      _ = 0 := by simpa using (coalitionCount_spec.2 2 2).2.1

example : ({1, 2} : Finset (Fin 3)) ∈ coalitionBin w 0 2 2 := by
  apply (((coalitionCount_spec.1 3 w 0).1 2 2).2 _).mpr
  decide

example : ∃! p : ℕ × ℕ, ({1, 2} : Finset (Fin 3)) ∈ coalitionBin w 0 p.1 p.2 := by
  exact (coalitionCount_spec.1 3 w 0).2.1 {1, 2} (by decide)

example : coalitionCount z 0 0 1 = 1 ∧ coalitionCount z 0 1 1 = 2 ∧
    coalitionCount z 0 0 0 = 1 := by
  obtain ⟨_, _, hsingle, hempty, _⟩ := coalitionCount_spec.1 4 z 0
  refine ⟨?_, ?_, hempty⟩
  · rw [hsingle]
    decide
  · rw [hsingle]
    decide

example : coalitionCount z 0 1 4 = 0 ∧ coalitionCount z 0 3 1 = 0 := by
  obtain ⟨_, _, _, _, hsize, hweight, _⟩ := coalitionCount_spec.1 4 z 0
  exact ⟨hsize 1 4 (by decide), hweight 3 1 (by decide)⟩

example : (∑ x ∈ Finset.range 3, ∑ c ∈ Finset.range 4, coalitionCount z 0 x c) = 8 := by
  have h := (coalitionCount_spec.1 4 z 0).2.2.2.2.2.2.1
  have ht : (∑ j ∈ Finset.univ.erase (0 : Fin 4), z j) = 2 := by decide
  simpa [ht] using h

example : ∃ c : ℕ, 0 < coalitionCount z 0 1 c := by
  apply ((coalitionCount_spec.1 4 z 0).2.2.2.2.2.2.2 1).mp
  exact ⟨{1, 2}, by decide, by decide⟩

example : ∃ S : Finset (Fin 4), S ⊆ Finset.univ.erase 0 ∧ ∑ j ∈ S, z j = 1 := by
  apply ((coalitionCount_spec.1 4 z 0).2.2.2.2.2.2.2 1).mpr
  have h := (coalitionCount_spec.1 4 z 0).2.2.1 1
  have hc : ((Finset.univ.erase (0 : Fin 4)).filter (fun j => z j = 1)).card = 2 := by
    decide
  exact ⟨1, by rw [h, hc]; decide⟩

end MathlibExtTest.ComputerScience.CoalitionCounts
