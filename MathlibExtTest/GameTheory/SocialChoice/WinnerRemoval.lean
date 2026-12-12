/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.WinnerRemoval

namespace MathlibExtTest.GameTheory.SocialChoice.WinnerRemoval

open MathlibExt.GameTheory.SocialChoice.WinnerRemoval

-- With no ballots the two procedures still both respect the fixed label priority.
private def empty : Election (Fin 3) where
  slate := Finset.univ
  ballots := []
  valid := by simp

private lemma finRange3 : List.finRange 3 = [0, 1, 2] := by decide

example : (countRanking empty).val = [0, 1, 2] ∧ survivor countRanking empty = some 0 := by
  simp (config := { decide := true }) [survivor, induced.eq_1, bottomChoice, countRanking,
    finRange3, firstVotes, Election.drop, empty]

-- One profile distinguishes taking the initial first candidate from repeatedly deleting the
-- bottom candidate. Four ABC, three BCA and two CBA ballots give first tallies 4,3,2.
private def nine : Election (Fin 3) where
  slate := Finset.univ
  ballots := [[0, 1, 2], [0, 1, 2], [0, 1, 2], [0, 1, 2],
    [1, 2, 0], [1, 2, 0], [1, 2, 0], [2, 1, 0], [2, 1, 0]]
  valid := by decide

example : (firstVotes nine 0, firstVotes nine 1, firstVotes nine 2) = (4, 3, 2) ∧
    (headChoice countRanking nine (by decide)).val = 0 ∧
    (firstVotes (nine.drop 2) 0, firstVotes (nine.drop 2) 1) = (4, 5) ∧
    survivor countRanking nine = some 1 := by
  simp (config := { decide := true }) [survivor, induced.eq_1, bottomChoice, headChoice, countRanking,
    finRange3, firstVotes, Election.drop, nine]

-- The witness refutes a single choice function on *all* states, not only an attempted rule
-- obtained by taking first-place votes. The same next state cannot have two different winners.
example : ¬ ∃ f : Choice (Fin 3), ∀ E, induced f E = (countRanking E).val := by
  obtain ⟨P, Q, _, _, _, _, _, incompatible⟩ := count_not_inducible
  rintro ⟨f, hf⟩; exact incompatible ⟨f, hf P, hf Q⟩

end MathlibExtTest.GameTheory.SocialChoice.WinnerRemoval
