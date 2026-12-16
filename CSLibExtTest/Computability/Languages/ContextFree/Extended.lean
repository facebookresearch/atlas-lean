/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.Extended

/-! # Tests for extended context-free grammars -/

namespace Cslib.Language.ExtendedContextFreeGrammar

private abbrev call : Symbol Bool Unit := .nonterminal ()
private abbrev mark : Symbol Bool Unit := .terminal true

private def branching : ExtendedContextFreeGrammar Bool Unit :=
  ⟨(), fun _ => (RegularExpression.char call).star * .char mark⟩

-- A single step can introduce any number of recursive calls, not just a bounded list of them.
private theorem branch (n : ℕ) : branching.Produces [call] (List.replicate n call ++ [mark]) := by
  refine ⟨(), _, Language.append_mem_mul (a := List.replicate n call) (b := [mark]) ?_ ?_,
    ContextFreeRule.Rewrites.input_output⟩
  · refine Language.mem_kstar.2 ⟨List.replicate n [call], by simp, ?_⟩
    intro x hx
    exact (List.mem_replicate.mp hx).2
  · rfl

private theorem eraseCall (p q : List (Symbol Bool Unit)) :
    branching.Produces (p ++ [call] ++ q) (p ++ [mark] ++ q) := by
  obtain ⟨a, w, hw, h⟩ := branch 0
  exact ⟨a, w, hw, (h.append_left p).append_right q⟩

example : [true, true, true] ∈ branching.language := by
  change branching.Derives [call] [mark, mark, mark]
  exact ((Relation.ReflTransGen.single (branch 2)).tail (eraseCall [call] [mark])).tail
    (eraseCall [] [mark, mark])

example : branching.language.IsContextFree := branching.isContextFree

-- A recursive call with no terminating alternative does not yield even the empty word.
private def loop : ExtendedContextFreeGrammar Bool Unit := ⟨(), fun _ => .char call⟩

example : [] ∉ loop.language := by
  intro hw
  have same {u v} (h : loop.Produces u v) : u = v := by
    obtain ⟨⟨⟩, w, hw, hrew⟩ := h
    have he : w = [call] := hw
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    simp [he]
  have invariant {u v} (h : loop.Derives u v) : u = v := by
    induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (same hs)
  exact List.cons_ne_nil _ _ (invariant hw)

end Cslib.Language.ExtendedContextFreeGrammar
