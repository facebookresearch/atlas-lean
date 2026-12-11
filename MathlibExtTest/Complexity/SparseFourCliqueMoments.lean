/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SparseFourCliqueMoments
import Mathlib.Tactic.NormNum

open MathlibExt.Combinatorics Finset
open scoped BigOperators

open MeasureTheory unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Combinatorics.RamseyErdosLowerBound

example (p : ℕ → I) (n : ℕ) (S T : {s : Finset (Fin n) // s.card = 4})
    (meet : (S.val ∩ T.val).card = 3) :
    (randomSubsetLaw (fun _ : Pair n => p n)).real
      (containsEvent (pairsIn S.val) ∩ containsEvent (pairsIn T.val)) = (p n : ℝ) ^ 9 := by
  have h := (sparse_four_clique_moments p).2.1 n S T
  simpa only [meet, show Nat.choose 3 2 = 3 by decide] using h
