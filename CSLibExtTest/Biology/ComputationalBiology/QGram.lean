/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Biology.ComputationalBiology.QGram

/-!
# Q-gram composition tests

Concrete equal compositions for a closed-walk rotation, two exchanged excursions,
an interleaved transposition, and overlapping vertices at gram length three. Evaluations of
`transpose` and `rotate`, a single transposition with a shared middle position, a string of
length exactly `q`, and a pair with different compositions that is not related.
-/

namespace CSLibExtTest.Biology.ComputationalBiology.QGram

open WantedExt.Biology.ComputationalBiology.QGramWanted
open Cslib.Bioinformatics.Assembly.DeBruijn

example : Related 2 ([0, 1, 0] : List ℕ) [1, 0, 1] := by
  apply qgram_composition_related 2 (by decide) _ _ (by decide) (by decide)
  apply Multiset.coe_eq_coe.mpr
  decide

example : Related 2 ([0, 1, 0, 2, 0] : List ℕ) [0, 2, 0, 1, 0] := by
  apply qgram_composition_related 2 (by decide) _ _ (by decide) (by decide)
  apply Multiset.coe_eq_coe.mpr
  decide

example : Related 2 ([0, 1, 2, 0, 3, 2] : List ℕ) [0, 3, 2, 0, 1, 2] := by
  apply qgram_composition_related 2 (by decide) _ _ (by decide) (by decide)
  apply Multiset.coe_eq_coe.mpr
  decide

example : Related 3 ([0, 1, 0, 1] : List ℕ) [1, 0, 1, 0] := by
  apply qgram_composition_related 3 (by decide) _ _ (by decide) (by decide)
  apply Multiset.coe_eq_coe.mpr
  decide

example : transpose 2 ([3, 0, 1, 0, 2, 0, 4] : List ℕ) 1 3 3 5 = [3, 0, 2, 0, 1, 0, 4] := by
  decide

example : rotate 2 ([0, 1, 0, 2, 0] : List ℕ) 2 = [0, 2, 0, 1, 0] := by
  decide

/-- The walk of `[3, 0, 1, 0, 2, 0, 4]` is not closed, and its two excursions from the vertex `[0]`
are exchanged by one transposition whose middle positions coincide (`b = c = 3`). -/
example : Related 2 ([3, 0, 1, 0, 2, 0, 4] : List ℕ) [3, 0, 2, 0, 1, 0, 4] := by
  have h := Related.transp (q := 2) ([3, 0, 1, 0, 2, 0, 4] : List ℕ) 1 3 3 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have he : transpose 2 ([3, 0, 1, 0, 2, 0, 4] : List ℕ) 1 3 3 5 = [3, 0, 2, 0, 1, 0, 4] := by
    decide
  rwa [he] at h

example : Related 2 ([5, 7] : List ℕ) [5, 7] := by
  apply qgram_composition_related 2 (by decide) _ _ (by decide) (by decide)
  rfl

example : ¬ Related 2 ([0, 1] : List ℕ) [1, 0] := by
  intro h
  have h' : (kmers 2 ([0, 1] : List ℕ)).Perm (kmers 2 [1, 0]) :=
    Multiset.coe_eq_coe.mp (Related.qGramMultiset_eq (by decide) h)
  revert h'
  decide

example : ¬ Related 2 ([0, 1, 0] : List ℕ) [0, 1] := fun h => by
  have := h.length_eq
  simp at this

end CSLibExtTest.Biology.ComputationalBiology.QGram
