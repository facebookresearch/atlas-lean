/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ReplaceAll

/-! # Tests for leftmost-longest matching and the replaceAll equations -/

namespace Cslib.Language.ReplaceAll

open RegularExpression

/-- The pattern `a|aa` over the alphabet `Fin 2`, where `a` is `0`. -/
private def aOrAA : RegularExpression (Fin 2) := char 0 + char 0 * char 0

-- On `aa`, the pattern `a|aa` selects the whole word as the match at the start.
example : IsLeftmostLongestMatch aOrAA [0, 0] [] [0, 0] [] :=
  ⟨rfl, Or.inl ⟨by decide, by decide,
    fun _ h hne => absurd (List.prefix_nil.mp h) hne,
    fun _ h hne => absurd (List.prefix_nil.mp h) hne⟩⟩

-- The first `a` alone is not selected: extending it by the next `a` still matches.
example : ¬ IsLeftmostLongestMatch aOrAA [0, 0] [] [0] [0] := by
  rintro ⟨-, ⟨-, -, -, h⟩ | ⟨h0, -⟩⟩
  · exact h [0] (List.prefix_refl _) (List.cons_ne_nil _ _) (by decide)
  · exact absurd h0 (by decide)

-- A later start is not leftmost: the match `a` at the second letter of `aa` is rejected.
example : ¬ IsLeftmostLongestMatch aOrAA [0, 0] [0] [0] [] := by
  rintro ⟨-, ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩⟩
  · exact h [] List.nil_prefix (List.cons_ne_nil _ _).symm
      (Language.mem_mul.2 ⟨[0], by decide, [0], trivial, rfl⟩)
  · exact List.cons_ne_nil _ _ h

private theorem mem_epsilon (w : List (Fin 2)) :
    w ∈ (1 : RegularExpression (Fin 2)).matches' ↔ w = [] := by
  simp

-- Any function satisfying the equations replaces the empty-word pattern in `a` (`0`) by `d`
-- (`1`) before the copied letter and again at the end, giving `dad`.
example (f : List (Fin 2) → RegularExpression (Fin 2) → List (Fin 2) → List (Fin 2))
    (hf : ReplaceAllSpec f) : f [0] 1 [1] = [1, 0, 1] := by
  obtain ⟨-, h2, h3, -⟩ := hf
  have hnil : f [] 1 [1] = [1] :=
    h2 [] [1] 1 ((mem_epsilon _).2 rfl)
      ⟨rfl, Or.inr ⟨(mem_epsilon _).2 rfl, (mem_epsilon _).2 rfl, rfl,
        fun _ h hne => absurd (List.prefix_nil.mp h) hne⟩⟩
  rw [h3 [0] [] [] [1] 0 1 ((mem_epsilon _).2 rfl) rfl
    ⟨rfl, Or.inr ⟨(mem_epsilon _).2 rfl, (mem_epsilon _).2 rfl, rfl,
      fun _ _ hne hm => hne ((mem_epsilon _).1 hm)⟩⟩, hnil]
  rfl

end Cslib.Language.ReplaceAll
