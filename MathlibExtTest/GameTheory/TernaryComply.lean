/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.TernaryComply

/-! Source: The examples in this file are verified here. -/

open MathlibExt.GameTheory.TernaryComply

namespace MathlibExtTest.GameTheory.TernaryComply

private instance (x : ℕ) : Decidable (InA x) := inferInstanceAs (Decidable (2 ∉ Nat.digits 3 x))

-- No offer fits, irrespective of which discrepancies are available.
example (D : Set ℕ) (n : ℕ) (h : n ≤ 1) : Losing D n := by
  rw [losing_iff_forall]; intro d _ hp hf; omega

-- Two separated ternary twos: both choices from this proposal leave the opponent losing.
example : mask 196 = 84 ∧ InA 84 ∧ Losing {d | InA d} (196 - 84) ∧
    Losing {d | InA d} (196 - 2 * 84) ∧ ¬ Losing {d | InA d} 196 := by
  exact ⟨by decide, by decide, (losing_iff_ternary _).2.mpr (by decide),
    (losing_iff_ternary _).2.mpr (by decide), fun h => (by decide : ¬ InA 196)
      ((losing_iff_ternary _).2.mp h)⟩

-- At 40 the legal proposal {9,18} has one losing and one winning follower.
-- The proposer cannot force the losing follower as in ordinary subtraction.
example : Losing Set.univ 40 ∧ Losing Set.univ (40 - 9) ∧ ¬ Losing Set.univ (40 - 18) :=
  ⟨(losing_iff_ternary _).1.mpr (by decide), (losing_iff_ternary _).1.mpr (by decide),
   fun h => (by decide : ¬ InA (40 - 18)) ((losing_iff_ternary _).1.mp h)⟩

-- Omitting 1 makes 0,1,2 losing even though larger ternary discrepancies remain available.
private def reduced : Set ℕ := {d | 1 < d ∧ InA d}

example : 9 ∈ reduced ∧ ∀ n ≤ 2, Losing reduced n := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn
  rw [losing_iff_forall]; intro d hd _ hf
  have hd' := hd.1
  omega

#print axioms MathlibExt.GameTheory.TernaryComply.losing_iff_ternary
#print axioms MathlibExt.GameTheory.TernaryComply.progression_of_strict_restriction

end MathlibExtTest.GameTheory.TernaryComply
