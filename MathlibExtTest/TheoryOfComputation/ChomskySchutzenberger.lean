/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.TheoryOfComputation.ChomskySchutzenberger

/-!
# Tests for the Chomsky-Schützenberger theorem

The grammar `S → a S b | ε` over `Bool` (with `a = true` and `b = false`) generates the words
`aⁿbⁿ`. Its language contains `ab`, and every word it generates has as many `a`s as `b`s. So in
the representation given by `chomsky_schutzenberger`, `ab` is the image of a Dyck word in the
regular language (the inclusion of the language in the image), and the image of every Dyck word
in the regular language is balanced, so `a` is not such an image (the reverse inclusion).
-/

namespace MathlibExtTest.TheoryOfComputation.ChomskySchutzenberger

open Cslib.ChomskySchutzenbergerWanted

/-- The grammar `S → a S b | ε`, with `a = true` and `b = false`. -/
private abbrev anbn : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal true, .nonterminal (), .terminal false]⟩, ⟨(), []⟩}

/-- `S ⇒ a S b ⇒ a b`. -/
private theorem ab_mem : [true, false] ∈ anbn.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  refine (ContextFreeGrammar.Produces.single (g := anbn)
    (w := [.terminal true, .nonterminal (), .terminal false]) ?_).trans
    (ContextFreeGrammar.Produces.single ?_)
  · exact ⟨⟨(), [.terminal true, .nonterminal (), .terminal false]⟩, by simp [anbn],
      ContextFreeRule.Rewrites.input_output⟩
  · exact ⟨⟨(), []⟩, by simp [anbn],
      ContextFreeRule.Rewrites.cons _ (ContextFreeRule.Rewrites.head [.terminal false])⟩

/-- Every sentential form derived from `S` has as many `a`s as `b`s. -/
private theorem count_eq_of_derives {u : List (Symbol Bool anbn.NT)}
    (h : anbn.Derives [.nonterminal anbn.initial] u) :
    u.count (.terminal true) = u.count (.terminal false) := by
  induction h with
  | refl => rfl
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hout : r.output.count (.terminal true) = r.output.count (.terminal false) := by
      simp only [anbn, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp
    simp only [List.count_append] at ih ⊢
    simp at ih
    omega

/-- Every word of the language has as many `a`s as `b`s. -/
private theorem count_eq_of_mem {w : List Bool} (h : w ∈ anbn.language) :
    w.count true = w.count false := by
  have := count_eq_of_derives h
  rwa [List.count_map_of_injective _ _ (fun _ _ h => Symbol.terminal.inj h),
    List.count_map_of_injective _ _ (fun _ _ h => Symbol.terminal.inj h)] at this

/- In the representation of `aⁿbⁿ` given by the theorem, `ab` is the image of a Dyck word in
the regular language, and the image of every Dyck word in the regular language has as many `a`s
as `b`s; in particular `a` is not such an image. -/
example :
    ∃ (k : ℕ) (R : Language (Fin k × Bool)) (φ : Fin k × Bool → List Bool), R.IsRegular ∧
      (∃ x ∈ dyckLanguage k ⊓ R, (x.map φ).flatten = [true, false]) ∧
      (∀ x ∈ dyckLanguage k ⊓ R, (x.map φ).flatten.count true = (x.map φ).flatten.count false) ∧
      ∀ x ∈ dyckLanguage k ⊓ R, (x.map φ).flatten ≠ [true] := by
  obtain ⟨k, R, φ, hR, hL⟩ := chomsky_schutzenberger (L := anbn.language) ⟨anbn, rfl⟩
  have himg : ∀ x ∈ dyckLanguage k ⊓ R, (x.map φ).flatten ∈ anbn.language := by
    intro x hx
    rw [hL]
    exact ⟨x, hx, rfl⟩
  refine ⟨k, R, φ, hR, ?_, fun x hx => count_eq_of_mem (himg x hx), fun x hx h => ?_⟩
  · have := ab_mem
    rwa [hL] at this
  · have := count_eq_of_mem (himg x hx)
    rw [h] at this
    simp at this

end MathlibExtTest.TheoryOfComputation.ChomskySchutzenberger
