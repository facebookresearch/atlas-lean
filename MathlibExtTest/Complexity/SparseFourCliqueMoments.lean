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

-- Two shared vertices span one shared edge, so the exponent is 12 - 1 = 11, not 12 - 2 = 10.
example (p : ℕ → I) (n : ℕ) (S T : {s : Finset (Fin n) // s.card = 4})
    (meet : (S.val ∩ T.val).card = 2) :
    (randomSubsetLaw (fun _ : Pair n => p n)).real
      (containsEvent (pairsIn S.val) ∩ containsEvent (pairsIn T.val)) = (p n : ℝ) ^ 11 := by
  have h := (sparse_four_clique_moments p).2.1 n S T
  simpa only [meet, show Nat.choose 2 2 = 1 by decide] using h

-- Identical four-sets share all six edges.
example (p : ℕ → I) (n : ℕ) (S : {s : Finset (Fin n) // s.card = 4}) :
    (randomSubsetLaw (fun _ : Pair n => p n)).real
      (containsEvent (pairsIn S.val) ∩ containsEvent (pairsIn S.val)) = (p n : ℝ) ^ 6 := by
  have h := (sparse_four_clique_moments p).2.1 n S S
  simpa only [inter_self, S.property, show Nat.choose 4 2 = 6 by decide] using h

-- On four vertices there is one four-set, so the expected count is p₄⁶.
example (p : ℕ → I) :
    ∫ ω, MathlibExt.Probability.Combinatorics.SecondMomentMethod.count
      (fun T : {s : Finset (Fin 4) // s.card = 4} => containsEvent (pairsIn T.val)) ω
      ∂(randomSubsetLaw (fun _ : Pair 4 => p 4)) = (p 4 : ℝ) ^ 6 := by
  have h := (sparse_four_clique_moments p).1 4
  simpa using h
