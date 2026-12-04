/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.ShotgunReads
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FinCases

/-!
# Tests for reconstructing a collection of words from its reads

Binary words of lengths 2 to 5 exercise reads at given starts, read multisets with repeated
reads, distinct factors inside one word and across words, a collection that is identifiable only
up to exchanging its two words, a collection that another collection with the same letters
imitates, a collection of distinct words whose reads a collection with a repeated word shares,
and the two reconstruction theorems on concrete collections.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Words.ShotgunReads

open MetaMathlibExt.ShotgunReads MetaMathlibExt.Words

/-! ### Reads -/

example : factorAt (![0, 1, 1, 0] : Fin 4 → Fin 2) 2 1 (by decide) = ![1, 1] := by decide

example : factorAt (![0, 1, 1, 0] : Fin 4 → Fin 2) 2 2 (by decide) = ![1, 0] := by decide

example : factorAt (![0, 1, 1, 0] : Fin 4 → Fin 2) 2 2 (by decide) ≠ ![0, 1] := by decide

example : factorAt (![0, 1, 1, 0] : Fin 4 → Fin 2) 3 0 (by decide) = ![0, 1, 1] := by decide

/-! ### Read multisets -/

example : reads 2 (![![0, 1, 1]] : Fin 1 → Fin 3 → Fin 2) = {![0, 1], ![1, 1]} := by decide

example : reads 2 (![![0, 1, 1]] : Fin 1 → Fin 3 → Fin 2) ≠ {![0, 1], ![1, 0]} := by decide

/-- The reads of a constant word repeat, and the multiset keeps both copies. -/
example : reads 2 (![![0, 0, 0]] : Fin 1 → Fin 3 → Fin 2) = {![0, 0], ![0, 0]} := by decide

example : reads 2 (![![0, 0, 0]] : Fin 1 → Fin 3 → Fin 2) ≠ {![0, 0]} := by decide

/-- Reads are collected over every word of the collection. -/
example : reads 1 (![![0, 1], ![1, 1]] : Fin 2 → Fin 2 → Fin 2) = {![0], ![1], ![1], ![1]} := by
  decide

example : reads 1 (![![0, 1], ![1, 1]] : Fin 2 → Fin 2 → Fin 2) ≠ {![0], ![1]} := by decide

/-- A read longer than the words gives no reads. -/
example : reads 3 (![![0, 1]] : Fin 1 → Fin 2 → Fin 2) = 0 := by decide

/-! ### Distinct factors -/

example : HasDistinctFactors 2 (![![0, 0, 1, 1]] : Fin 1 → Fin 4 → Fin 2) := by
  unfold HasDistinctFactors
  decide

example : ¬ HasDistinctFactors 2 (![![0, 1, 0, 1]] : Fin 1 → Fin 4 → Fin 2) := by
  unfold HasDistinctFactors
  decide

/-- Factors of different words must differ too. -/
example : ¬ HasDistinctFactors 1 (![![0, 1], ![1, 1]] : Fin 2 → Fin 2 → Fin 2) := by
  unfold HasDistinctFactors
  decide

/-- Each of `01` and `10` has distinct letters, but the letter `0` occurs in both words. -/
example : ¬ HasDistinctFactors 1 (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → Fin 2) := by
  unfold HasDistinctFactors
  decide

example : HasDistinctFactors 2 (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → Fin 2) := by
  unfold HasDistinctFactors
  decide

/-! ### Identifiability -/

/-- The collection `00, 11` is identifiable from its length-2 reads, and the exchanged collection
`11, 00` is one of the collections with the same reads. -/
example : IsIdentifiable 2 (![![0, 0], ![1, 1]] : Fin 2 → Fin 2 → Fin 2) := by
  have key : ∀ Y : Fin 2 → Fin 2 → Fin 2,
      reads 2 Y = reads 2 (![![0, 0], ![1, 1]] : Fin 2 → Fin 2 → Fin 2) →
        Y = ![![0, 0], ![1, 1]] ∨ Y = ![![1, 1], ![0, 0]] := by
    decide
  intro Y hY
  rcases key Y hY with h | h
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨Equiv.swap 0 1, by rw [h]; decide⟩

/-- Exchanging the two words is a relabelling, so it has the same reads. -/
example : reads 2 (![![1, 1], ![0, 0]] : Fin 2 → Fin 2 → Fin 2) =
    reads 2 (![![0, 0], ![1, 1]] : Fin 2 → Fin 2 → Fin 2) := by
  decide

/-- From single letters, `010, 111` cannot be told apart from `001, 111`. -/
example : ¬ IsIdentifiable 1 (![![0, 1, 0], ![1, 1, 1]] : Fin 2 → Fin 3 → Fin 2) := by
  intro h
  obtain ⟨σ, hσ⟩ := h ![![0, 0, 1], ![1, 1, 1]] (by decide)
  have key : ∀ k : Fin 2,
      (![0, 0, 1] : Fin 3 → Fin 2) ≠ (![![0, 1, 0], ![1, 1, 1]] : Fin 2 → Fin 3 → Fin 2) k := by
    decide
  exact key (σ 0) (congrFun hσ 0)

/-- The words `00000, 10001, 00001, 10000` have the length-3 reads of
`00001, 10000, 00001, 10000`, which repeats two words, so no permutation relabels one into the
other. -/
example : ¬ IsIdentifiable 3
    (![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 1], ![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0]] :
      Fin 4 → Fin 5 → Fin 2) := by
  intro h
  obtain ⟨σ, hσ⟩ := h ![![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0], ![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0]]
    (by decide)
  have hX : Function.Injective
      (![![0, 0, 0, 0, 0], ![1, 0, 0, 0, 1], ![0, 0, 0, 0, 1], ![1, 0, 0, 0, 0]] :
        Fin 4 → Fin 5 → Fin 2) := by
    decide
  have e := (congrFun hσ 0).symm.trans (congrFun hσ 2)
  exact absurd (σ.injective (hX e)) (by decide)

/-- The length-2 factors `00, 01, 11, 10` of `001, 110` are distinct, so its length-3 reads
determine it. -/
example : IsIdentifiable 3 (![![0, 0, 1], ![1, 1, 0]] : Fin 2 → Fin 3 → Fin 2) :=
  isIdentifiable_of_hasDistinctFactors (by decide) le_rfl (by
    unfold HasDistinctFactors
    decide)

/-- The words `0110` and `1111` share the factor `11` at start 1 and differ before and after
it, so their length-2 reads do not determine them. -/
example : ¬ IsIdentifiable 2 (![![0, 1, 1, 0], ![1, 1, 1, 1]] : Fin 2 → Fin 4 → Fin 2) :=
  not_isIdentifiable_of_swap (m := 0) (m' := 1) (by decide) 1 (by decide)
    ⟨0, by decide, by decide⟩ ⟨3, by decide, by decide⟩

/-- The exchange of tails behind `not_isIdentifiable_of_swap`: `0111, 1110` has the reads of
`0110, 1111` and is not a relabelling of it. -/
example : reads 2 (![![0, 1, 1, 1], ![1, 1, 1, 0]] : Fin 2 → Fin 4 → Fin 2) =
    reads 2 (![![0, 1, 1, 0], ![1, 1, 1, 1]] : Fin 2 → Fin 4 → Fin 2) := by
  decide

end MathlibExtTest.Combinatorics.Words.ShotgunReads
