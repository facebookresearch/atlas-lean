/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SmallestGrammarDefs

namespace MetaMathlibExt.Complexity.NPComplete.SmallestGrammar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when the decided proposition holds. -/
private theorem dec_bitEncode (i : SmallestGrammarInstance) :
    smallestGrammarDec (bitEncode i) = true ↔
      SmallestGrammarFeasible i := by
  simp [smallestGrammarDec, bitDecode_bitEncode]

/-- The grammar with one nonterminal and the single rule `S → 0`. -/
private def gr : ContextFreeGrammar ℕ where
  NT := Unit
  initial := ()
  rules := {⟨(), [Symbol.terminal 0]⟩}

/-- `S → 0` generates exactly the word `0`. -/
private theorem gr_language : gr.language = {[0]} := by
  ext x
  constructor
  · intro h
    change gr.Derives [Symbol.nonterminal ()] (x.map Symbol.terminal) at h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨u, ⟨r, hr, hrw⟩, hrest⟩
    · cases x with
      | nil => simp at h
      | cons _ _ => simp at h
    · have hr' : r = ⟨(), [Symbol.terminal 0]⟩ := Finset.mem_singleton.1 hr
      subst hr'
      cases hrw with
      | head =>
        rcases Relation.ReflTransGen.cases_head hrest with h | ⟨_, ⟨r', _, hrw'⟩, _⟩
        · change [Symbol.terminal 0] = List.map Symbol.terminal x at h
          rcases x with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at h
          rw [h]
          rfl
        · change r'.Rewrites [Symbol.terminal 0] _ at hrw'
          cases hrw' with
          | cons _ h => cases h
      | cons _ h => cases h
  · intro h
    change x = [0] at h
    subst h
    exact ContextFreeGrammar.Produces.single
      ⟨_, Finset.mem_singleton_self _, ContextFreeRule.Rewrites.input_output⟩

/-- `S → 0` has size `1`, the one symbol on its right side. -/
private theorem gr_size : grammarSize gr = 1 := by
  simp [grammarSize, gr]

/-- The word `0` has a grammar of size `1`. -/
example : smallestGrammarDec (bitEncode (([0], 1) : SmallestGrammarInstance)) = true :=
  (dec_bitEncode _).2 ⟨gr, gr_language, gr_size.le⟩

/-- A grammar of size `0` has only rules `A → ε`, which never produce a terminal, so it cannot
generate `0`: bound `0` fails. -/
private theorem zero_infeasible :
    ¬ SmallestGrammarFeasible (([0], 0) : SmallestGrammarInstance) := by
  rintro ⟨g, hlang, hsize⟩
  have hempty : ∀ r ∈ g.rules, r.output = [] := fun r hr =>
    List.length_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hsize)) r hr)
  have hall : ∀ v, g.Derives [Symbol.nonterminal g.initial] v →
      ∀ s ∈ v, ∃ A, s = Symbol.nonterminal A := by
    intro v hv
    induction hv with
    | refl => intro s hs; exact ⟨g.initial, List.mem_singleton.1 hs⟩
    | tail _ hp ih =>
      obtain ⟨r, hr, hrw⟩ := hp
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      intro s hs
      rw [hempty r hr, List.append_nil, List.mem_append] at hs
      exact ih s (by simp only [List.mem_append]; tauto)
  have h0 : [0] ∈ g.language := by rw [hlang]; rfl
  obtain ⟨A, hA⟩ := hall _ h0 (Symbol.terminal 0) (by simp)
  cases hA

/-- The decision problem rejects the word `0` with bound `0`. -/
example : smallestGrammarDec (bitEncode (([0], 0) : SmallestGrammarInstance)) = false := by
  cases hd : smallestGrammarDec (bitEncode (([0], 0) : SmallestGrammarInstance))
  · rfl
  · exact absurd ((dec_bitEncode _).1 hd) zero_infeasible

/-- The grammar must generate the word and nothing else: `S → 0` generates `0`, so it is not a
grammar for the empty word. -/
example : gr.language ≠ {[]} := fun h => by
  have : [0] ∈ gr.language := by rw [gr_language]; rfl
  rw [h] at this
  exact List.cons_ne_nil _ _ this

/-- A lone continuation bit is a truncated instance encoding. -/
example : smallestGrammarDec [true] = false := by
  have h : bitDecode (α := SmallestGrammarInstance) [true] = none := rfl
  simp [smallestGrammarDec, h]

end MetaMathlibExt.Complexity.NPComplete.SmallestGrammar
