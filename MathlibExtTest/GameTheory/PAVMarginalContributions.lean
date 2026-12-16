/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.PAVMarginalContributions
import Mathlib.Tactic.NormNum

/-!
# Tests for marginal contributions under proportional approval voting

A non-degenerate approval election with three voters and four candidates, committee size
`k = 2` and committee `W = {0, 1}`: voter `0` approves `{0, 1, 2}`, voter `1` approves
`{1}` and voter `2` approves `{2, 3}`. Two voters are represented by `W` and one is not;
adding `c = 2` is approved by two voters with `|A i ∩ W|` equal to `2` and `0`, while
adding `c = 3` is approved by one voter with `|A i ∩ W|` equal to `0`. These instances
exercise the represented and unrepresented cases of
`MathlibExt.GameTheory.SocialChoice.ApprovalCommittee.pavScore_marginal_contributions`,
its bound, and its addition formula with distinct denominators.

## Main results

* `MathlibExtTest.GameTheory.PAVMarginalContributions.test_removal_eq_two`: the removal
  total equals `2`.
* `MathlibExtTest.GameTheory.PAVMarginalContributions.test_card_le`: the represented
  count is at most `3`.
* `MathlibExtTest.GameTheory.PAVMarginalContributions.test_addition_c2`: adding `2`
  increases the score by `4 / 3`.
* `MathlibExtTest.GameTheory.PAVMarginalContributions.test_addition_c3`: adding `3`
  increases the score by `1`.
-/

namespace MathlibExtTest.GameTheory.PAVMarginalContributions

open MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

private def testBallots : Fin 3 → Finset (Fin 4) := ![{0, 1, 2}, {1}, {2, 3}]

private def testCommittee : Finset (Fin 4) := {0, 1}

/-- The removal total on `testBallots` and `testCommittee` equals the number of
represented voters, which is `2`. -/
theorem test_removal_eq_two :
    (∑ w ∈ testCommittee, (pavScore testBallots testCommittee -
      pavScore testBallots (testCommittee.erase w))) = 2 := by
  have h := (pavScore_marginal_contributions testBallots 2 (by decide) (by decide)
    testCommittee rfl).1
  rw [h]
  have hcard : (Finset.univ.filter fun i : Fin 3 =>
      (testBallots i ∩ testCommittee).Nonempty).card = 2 := by decide
  rw [hcard]
  rfl

/-- The represented count on `testBallots` and `testCommittee` is at most the number of
voters. -/
theorem test_card_le :
    (Finset.univ.filter fun i : Fin 3 =>
      (testBallots i ∩ testCommittee).Nonempty).card ≤ Fintype.card (Fin 3) := by
  have h := (pavScore_marginal_contributions testBallots 2 (by decide) (by decide)
    testCommittee rfl).2.1
  exact h

/-- Adding candidate `2` on `testBallots` and `testCommittee` increases the PAV score by
`4 / 3`: voters `0` and `2` approve `2` with `|A i ∩ W|` equal to `2` and `0`. -/
theorem test_addition_c2 :
    pavScore testBallots (insert (2 : Fin 4) testCommittee) -
      pavScore testBallots testCommittee = 4 / 3 := by
  have hmem : (2 : Fin 4) ∉ testCommittee := by decide
  have h := (pavScore_marginal_contributions testBallots 2 (by decide) (by decide)
    testCommittee rfl).2.2 (2 : Fin 4) hmem
  rw [h]
  have hfilter : Finset.univ.filter (fun i : Fin 3 => (2 : Fin 4) ∈ testBallots i) =
      {0, 2} := by decide
  rw [hfilter, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 : (testBallots 0 ∩ testCommittee).card = 2 := by decide
  have h2 : (testBallots 2 ∩ testCommittee).card = 0 := by decide
  rw [h0, h2]
  norm_num

/-- Adding candidate `3` on `testBallots` and `testCommittee` increases the PAV score by
`1`: only voter `2` approves `3` with `|A i ∩ W|` equal to `0`. -/
theorem test_addition_c3 :
    pavScore testBallots (insert (3 : Fin 4) testCommittee) -
      pavScore testBallots testCommittee = 1 := by
  have hmem : (3 : Fin 4) ∉ testCommittee := by decide
  have h := (pavScore_marginal_contributions testBallots 2 (by decide) (by decide)
    testCommittee rfl).2.2 (3 : Fin 4) hmem
  rw [h]
  have hfilter : Finset.univ.filter (fun i : Fin 3 => (3 : Fin 4) ∈ testBallots i) =
      {2} := by decide
  rw [hfilter, Finset.sum_singleton]
  have h2 : (testBallots 2 ∩ testCommittee).card = 0 := by decide
  rw [h2]
  norm_num

end MathlibExtTest.GameTheory.PAVMarginalContributions
