/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositionOddTernary
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

open List

namespace MetaMathlibExt.PositionalColoredCompositionOddTernaryTest

private def allowed (w : List (Fin 3)) : Prop := ¬ [0, 1] <:+: w ∧ ¬ [1, 2] <:+: w

private instance (w : List (Fin 3)) : Decidable (allowed w) := by
  unfold allowed
  infer_instance

private def words (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter fun f => allowed (List.ofFn f)

private theorem ncard_words (n : ℕ) :
    {w : List (Fin 3) | w.length = n ∧ ¬ [0, 1] <:+: w ∧ ¬ [1, 2] <:+: w}.ncard =
      (words n).card := by
  rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun f : words n => ?_) ?_ |>.symm
  · exact ⟨List.ofFn f.1, List.length_ofFn, (Finset.mem_filter.mp f.2).2⟩
  · constructor
    · intro f g h
      exact Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
    · rintro ⟨w, hw, h⟩
      let f : Fin n → Fin 3 := fun i => w[i.val]'(by omega)
      have hf : List.ofFn f = w := by
        subst n
        exact List.ofFn_getElem
      exact ⟨⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf ▸ h⟩⟩, Subtype.ext hf⟩

-- These counts independently enumerate all words, not just witnesses to the theorem.
example : positionalColoredCompositionCount 2 1 1 = 1 := by
  rw [odd_eq_ternaryStrings_avoiding 1 (by decide), ncard_words]
  decide

example : positionalColoredCompositionCount 2 1 2 = 3 := by
  rw [odd_eq_ternaryStrings_avoiding 2 (by decide), ncard_words]
  decide

example : positionalColoredCompositionCount 2 1 3 = 7 := by
  rw [odd_eq_ternaryStrings_avoiding 3 (by decide), ncard_words]
  decide

example : positionalColoredCompositionCount 2 1 5 = 37 := by
  rw [odd_eq_ternaryStrings_avoiding 5 (by decide), ncard_words]
  decide

-- Each rejected word contains just one of the two forbidden factors.
example : [0, 1] <:+: ([2, 0, 1, 0] : List (Fin 3)) ∧ ¬ [1, 2] <:+: [2, 0, 1, 0] := by
  decide
example : [1, 2] <:+: ([2, 1, 2, 0] : List (Fin 3)) ∧ ¬ [0, 1] <:+: [2, 1, 2, 0] := by
  decide
example : ¬ allowed [2, 0, 1, 0] := by decide
example : ¬ allowed [2, 1, 2, 0] := by decide

-- Two adjacent delimiters, leaving the leading, intermediate and trailing pieces empty.
example : allowed [0, 2, 0, 2] := by decide
-- Two delimiters with three nonempty pieces of different lengths.
example : allowed [2, 1, 1, 0, 0, 2, 1, 0, 0, 2, 2] := by decide

end MetaMathlibExt.PositionalColoredCompositionOddTernaryTest
