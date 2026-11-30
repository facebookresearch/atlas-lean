/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO
import MathlibExt.Combinatorics.Words.MetaAutomaticOneInitialValues

namespace MetaMathlibExt

private def testStep (q d : ℕ) : ℕ :=
  ([[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]].getD q []).getD d 0

private theorem value_two : metaAutomaticOne 2 = true := by
  obtain ⟨h0, h1⟩ := metaAutomaticOne_initial_values
  simpa [h0, h1] using (metaAutomaticOne_rec 0).2.2.1

private theorem value_six : metaAutomaticOne 6 = true := by
  simpa [metaAutomaticOne_initial_values.2, value_two] using (metaAutomaticOne_rec 1).2.2.1

-- Check the MSD table against the independent recurrence, exercising all four states.
example :
    [0, 1, 2, 3, 6, 7, 14, 25].map (fun n =>
      decide (((Nat.digits 4 n).reverse.foldl testStep 0) % 2 = 1)) =
    [0, 1, 2, 3, 6, 7, 14, 25].map metaAutomaticOne := by
  obtain ⟨h0, h1⟩ := metaAutomaticOne_initial_values
  have h3 : metaAutomaticOne 3 = false := by
    simpa [h0, h1] using (metaAutomaticOne_rec 0).2.2.2
  have h7 : metaAutomaticOne 7 = false := by
    simpa [h1, value_two] using (metaAutomaticOne_rec 1).2.2.2
  have h14 : metaAutomaticOne 14 = false := by
    simpa [h3, h7] using (metaAutomaticOne_rec 3).2.2.1
  have h25 : metaAutomaticOne 25 = false := by
    simpa [value_six] using (metaAutomaticOne_rec 6).2.1 (by decide)
  simp only [List.map_cons, List.map_nil, h0, h1, value_two, h3, value_six, h7, h14, h25]
  decide

-- The LSD words for zero and six still give the correct outputs when padded with high zeros.
example :
    ([[], [0, 0], [2, 1], [2, 1, 0, 0]] : List (List ℕ)).map (fun ds =>
      decide (ds.foldr (fun d q => testStep q d) 0 % 2 = 1)) =
    [metaAutomaticOne 0, metaAutomaticOne 0, metaAutomaticOne 6, metaAutomaticOne 6] := by
  rw [metaAutomaticOne_initial_values.1, value_six]
  decide

example : IsKAutomaticSequence 4 metaAutomaticOne := metaAutomaticOne_dfao.1

-- The MSD word `12` ends in state 3; reading `21` instead would end in state 2.
example : metaAutomaticOne 6 = true := by
  rw [metaAutomaticOne_dfao.2 6]
  decide

end MetaMathlibExt
