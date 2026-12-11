/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Economics.MechanismDesign.EvidenceGameCounterexamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for evidence games whose equilibria differ from the optimal mechanism

* The game of the first theorem exists, with three equally likely types of values `0`, `2` and `4`.
  Its optimal mechanism outcome is `(0, 3, 3)`, the outcome `(2, 2, 2)` of the theorem's second
  equilibrium is not an optimal mechanism outcome, and that equilibrium fails (A0).
* The game of the second theorem exists, with four equally likely types of values `0`, `3`, `10`
  and `11`. Its equilibrium satisfying (A0) and (P0) mixes, the uninformative outcome `(6, 6, 6, 6)`
  is not an optimal mechanism outcome, and the conditional value rewards the unused message `10`
  with `5`.
-/

namespace DomainsTest.Economics.MechanismDesign.EvidenceGameCounterexamples

open Finset Domains.Economics.MechanismDesign.EvidenceGames
  Domains.Economics.MechanismDesign.EvidenceGames.EvidenceGame

/-- The game with types of values `0`, `2` and `4` and messages `{0}`, `{0, 2, 4}` and `{0, 4}`. -/
noncomputable def game3 : EvidenceGame (Fin 3) where
  prior _ := 1 / 3
  prior_pos _ := by norm_num
  sum_prior := by
    rw [Fin.sum_univ_three]
    norm_num
  messages := ![{0}, {0, 1, 2}, {0, 2}]
  mem_messages_self := by decide
  mem_messages_trans := by
    intro t s r
    revert t s r
    decide
  payoff t x := -(x - ![0, 2, 4] t) ^ 2
  isSinglePeaked_mix q hq := isSinglePeaked_sum_quad _ q hq.2

/-- The game with types of values `0`, `3`, `10` and `11` and messages `T`, `{3}`, `{3, 10}` and
`{3, 11}`. -/
noncomputable def game4 : EvidenceGame (Fin 4) where
  prior _ := 1 / 4
  prior_pos _ := by norm_num
  sum_prior := by
    rw [Fin.sum_univ_four]
    norm_num
  messages := ![{0, 1, 2, 3}, {1}, {1, 2}, {1, 3}]
  mem_messages_self := by decide
  mem_messages_trans := by
    intro t s r
    revert t s r
    decide
  payoff t x := -(x - ![0, 3, 10, 11] t) ^ 2
  isSinglePeaked_mix q hq := isSinglePeaked_sum_quad _ q hq.2

-- The first game's optimal mechanism outcome is `(0, 3, 3)`.
example : game3.IsOptimalMechanismOutcome ![0, 3, 3] :=
  ((outcome_ne_of_not_satisfiesA0 game3 (fun _ => rfl) rfl fun _ _ => rfl).1 _).2 rfl

-- The outcome `(2, 2, 2)` of its second equilibrium is not an optimal mechanism outcome.
example : ¬ game3.IsOptimalMechanismOutcome ![2, 2, 2] := fun h => by
  have h' := ((outcome_ne_of_not_satisfiesA0 game3 (fun _ => rfl) rfl fun _ _ => rfl).1 _).1 h
  have := congrFun h' 0
  norm_num at this

-- The second equilibrium fails (A0), since type `2` could reveal itself and does not.
example : ¬ game3.SatisfiesA0 ![![1, 0, 0], ![0, 0, 1], ![1, 0, 0]] ![2, 2, 2] :=
  (outcome_ne_of_not_satisfiesA0 game3 (fun _ => rfl) rfl fun _ _ => rfl).2.2.2.2.1

-- The second game's equilibrium satisfying (A0) and (P0): type `0` mixes `3/7` and `4/7`.
example : game4.IsEquilibrium ![![0, 0, 3 / 7, 4 / 7], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
    ![0, 3, 7, 7] :=
  (((outcome_ne_of_conditionalValue game4 (fun _ => rfl) rfl fun _ _ => rfl).1 _ _).2
    ⟨rfl, rfl⟩).1

-- The uninformative outcome `(6, 6, 6, 6)` is not an optimal mechanism outcome.
example : ¬ game4.IsOptimalMechanismOutcome ![6, 6, 6, 6] := fun h => by
  have h' := ((outcome_ne_of_conditionalValue game4 (fun _ => rfl) rfl fun _ _ => rfl).2.2.1 _).1 h
  have := congrFun h' 1
  norm_num at this

-- The value of the prior conditioned on the types that can send `10`, types `0` and `10`, is `5`.
example : game4.setValue {0, 2} = 5 := by
  rw [game4.setValue_eq (v := ![0, 3, 10, 11]) (fun _ _ => rfl) (insert_nonempty _ _)]
  simp [game4]
  norm_num

end DomainsTest.Economics.MechanismDesign.EvidenceGameCounterexamples
