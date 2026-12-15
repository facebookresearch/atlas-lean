/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Logics.Propositional.CNF.RegularResolution

/-! # Tests for variable-copy padding and path regularity -/

namespace CSLibExtTest.RegularResolution

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.CNF

private def single : CNF := [[(0, true)]]

-- Three levels for one variable add four clauses in both implication directions.
example : single.regularResolutionPadding 3 =
    [[(0, true)], [(1, false), (2, true)], [(1, true), (2, false)],
      [(2, false), (0, true)], [(2, true), (0, false)]] := by decide

example : single.regularResolutionPadding 0 = single := by decide
example : single.regularResolutionPadding 1 = single := by decide

-- Variable counting treats duplicate literals and repeated clauses as occurrences of one variable.
example : CNF.resolutionVariables [[(2, true), (2, false)], [(2, true)]] = [2] := by decide

private def repeatedPivot : ResolutionProof := #[
  .leaf [(0, true), (1, true)], .leaf [(0, false), (2, true)],
  .resolve 0 0 1 [(1, true), (2, true)], .leaf [(1, false), (0, true)],
  .resolve 1 2 3 [(0, true), (2, true)], .leaf [(0, false)], .resolve 0 4 5 [(2, true)]]

private theorem repeatedPivot_path : repeatedPivot.IsPath [0, 2, 4, 6] := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  · refine .cons_cons ?_ (.cons_cons ?_ (.cons_cons ?_ (.singleton 6)))
    · exact ⟨by decide, 0, 0, 1, _, rfl, Or.inl rfl⟩
    · exact ⟨by decide, 1, 2, 3, _, rfl, Or.inl rfl⟩
    · exact ⟨by decide, 0, 4, 5, _, rfl, Or.inl rfl⟩

-- The repeated pivot is separated by another pivot on the same path.
example : ¬ repeatedPivot.IsRegular := by
  intro hr
  have hn := hr [0, 2, 4, 6] repeatedPivot_path
  change [0, 1, 0].Nodup at hn
  simp at hn

end CSLibExtTest.RegularResolution
