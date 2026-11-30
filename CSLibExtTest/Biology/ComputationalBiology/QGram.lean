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
an interleaved transposition, and overlapping vertices at gram length three.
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

end CSLibExtTest.Biology.ComputationalBiology.QGram
