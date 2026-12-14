/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationTheory.HEDTagStringGrammar
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Tests for `CSLibExt.InformationTheory.HEDTagStringGrammar`: derivations of a single tag and of
a parenthesized group of two tags, the token strings of the corresponding syntax trees, and, from
an invariant that every derivation step preserves, the rejection of the empty string, empty
parentheses, and leading, trailing and consecutive commas. -/

namespace CSLibExtTest.InformationTheory.HEDTagStringGrammar

open InformationTheory.HED

instance : DecidableEq hedGrammar.NT := inferInstanceAs (DecidableEq HEDNonterminal)

/-- A nonterminal of the grammar. -/
abbrev nt (n : HEDNonterminal) : Symbol HEDToken hedGrammar.NT := .nonterminal n

/-- A terminal of the grammar. -/
abbrev tm (t : HEDToken) : Symbol HEDToken hedGrammar.NT := .terminal t

/-- One application of a rule of the grammar, inside the context `p`, `q`. -/
theorem step (n : HEDNonterminal) (out : List (Symbol HEDToken hedGrammar.NT))
    (hr : (⟨n, out⟩ : ContextFreeRule HEDToken hedGrammar.NT) ∈ hedGrammar.rules)
    (p q : List (Symbol HEDToken hedGrammar.NT)) :
    hedGrammar.Produces (p ++ [nt n] ++ q) (p ++ out ++ q) :=
  ⟨_, hr, ContextFreeRule.rewrites_of_exists_parts ⟨n, out⟩ p q⟩

/-- A single tag is a HED string: `S ⇒ I E' ⇒ TAG E' ⇒ TAG`. -/
theorem tag_mem_language : [HEDToken.tag] ∈ hedGrammar.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have h1 := step .S [nt .I, nt .ETail] (by decide) [] []
  have h2 := step .I [tm .tag] (by decide) [] [nt .ETail]
  have h3 := step .ETail [] (by decide) [tm .tag] []
  simp only [List.nil_append, List.append_nil, List.cons_append] at h1 h2 h3
  exact ((h1.single.trans_produces h2).trans_produces h3)

/-- A parenthesized group of two tags is a HED string:
`S ⇒ I E' ⇒ ( E ) E' ⇒ ( I E' ) E' ⇒ ( TAG E' ) E' ⇒ ( TAG , I E' ) E' ⇒ ( TAG , TAG E' ) E'
⇒ ( TAG , TAG ) E' ⇒ ( TAG , TAG )`. -/
theorem group_mem_language :
    [HEDToken.lparen, .tag, .comma, .tag, .rparen] ∈ hedGrammar.language := by
  rw [ContextFreeGrammar.mem_language_iff]
  have h1 := step .S [nt .I, nt .ETail] (by decide) [] []
  have h2 := step .I [tm .lparen, nt .E, tm .rparen] (by decide) [] [nt .ETail]
  have h3 := step .E [nt .I, nt .ETail] (by decide) [tm .lparen] [tm .rparen, nt .ETail]
  have h4 := step .I [tm .tag] (by decide) [tm .lparen] [nt .ETail, tm .rparen, nt .ETail]
  have h5 := step .ETail [tm .comma, nt .I, nt .ETail] (by decide) [tm .lparen, tm .tag]
    [tm .rparen, nt .ETail]
  have h6 := step .I [tm .tag] (by decide) [tm .lparen, tm .tag, tm .comma]
    [nt .ETail, tm .rparen, nt .ETail]
  have h7 := step .ETail [] (by decide) [tm .lparen, tm .tag, tm .comma, tm .tag]
    [tm .rparen, nt .ETail]
  have h8 := step .ETail [] (by decide) [tm .lparen, tm .tag, tm .comma, tm .tag, tm .rparen] []
  simp only [List.nil_append, List.append_nil, List.cons_append] at h1 h2 h3 h4 h5 h6 h7 h8
  exact (((((((h1.single.trans_produces h2).trans_produces h3).trans_produces h4).trans_produces
    h5).trans_produces h6).trans_produces h7).trans_produces h8)

/-- The syntax tree `Event(Group(Atom a, Atom b))` has the token string `( TAG , TAG )`. -/
example : (HEDEvent.mk (HEDItem.group (.atom "a") [.atom "b"]) []).tokens =
    [HEDToken.lparen, .tag, .comma, .tag, .rparen] := by
  simp [HEDEvent.tokens, HEDItem.tokens, HEDItem.tailTokens]

/-- The syntax tree `Event(Atom a, Atom b)` has the token string `TAG , TAG`, which differs from
that of the group of the same two tags. -/
example : (HEDEvent.mk (HEDItem.atom "a") [.atom "b"]).tokens = [HEDToken.tag, .comma, .tag] := by
  simp [HEDEvent.tokens, HEDItem.tokens, HEDItem.tailTokens]

/-- A symbol of a sentential form of `hedGrammar`. -/
abbrev Sym := Symbol HEDToken hedGrammar.NT

/-- Whether a symbol may begin a sentential form, or follow a comma or an opening parenthesis;
`none` stands for either end of the form. -/
def leads : Option Sym → Bool
  | some (.terminal .tag) | some (.terminal .lparen) => true
  | some (.nonterminal n) => match (n : HEDNonterminal) with
    | .ETail => false
    | _ => true
  | _ => false

/-- Whether a symbol must be followed by one that `leads`: the start of the form, a comma or an
opening parenthesis. -/
def needsLead : Option Sym → Bool
  | none | some (.terminal .comma) | some (.terminal .lparen) => true
  | _ => false

/-- The adjacency condition of the invariant. -/
def adj (x y : Option Sym) : Prop := needsLead x = true → leads y = true

instance : DecidableRel adj := fun _ _ => inferInstanceAs (Decidable (_ → _))

/-- The invariant: the form, between two end markers, is nonempty, starts with no comma, ends
with no comma, and has no `,,`, `(,`, `,)` or `()`. -/
def FormOK (u : List Sym) : Prop := (none :: (u.map some ++ [none])).IsChain adj

instance : DecidablePred FormOK := fun _ => inferInstanceAs (Decidable (List.IsChain _ _))

/-- Replacing `x` by `out` keeps an `IsChain` when it does so between any two neighbours. -/
theorem isChain_replace {α : Type*} {R : α → α → Prop} {x : α} {P Q out : List α}
    (hP : P ≠ []) (hQ : Q ≠ [])
    (h : ∀ a b, R a x → R x b → (a :: out ++ [b]).IsChain R)
    (hc : (P ++ x :: Q).IsChain R) : (P ++ (out ++ Q)).IsChain R := by
  obtain ⟨p, a, rfl⟩ : ∃ p a, P = p ++ [a] := by
    rcases List.eq_nil_or_concat P with h | ⟨p, a, h⟩
    · exact absurd h hP
    · exact ⟨p, a, by simpa using h⟩
  obtain ⟨b, q, rfl⟩ : ∃ b q, Q = b :: q := by
    cases Q with
    | nil => exact absurd rfl hQ
    | cons b q => exact ⟨b, q, rfl⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hc ⊢
  rw [List.isChain_append] at hc ⊢
  obtain ⟨hp, hm, hj⟩ := hc
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at hm
  obtain ⟨hax, hxb, hbq⟩ := hm
  refine ⟨hp, ?_, by simpa using hj⟩
  have := (h a b hax hxb).append_overlap (l₁ := a :: out) (l₂ := [b]) (l₃ := q)
    (by simpa using hbq) (by simp)
  simpa using this

/-- Every derivation step of `hedGrammar` preserves the invariant. -/
theorem formOK_step {u v : List Sym} (huv : hedGrammar.Produces u v) (hu : FormOK u) :
    FormOK v := by
  obtain ⟨r, hr, hrw⟩ := huv
  obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.1 hrw
  unfold FormOK at hu ⊢
  have e1 : none :: ((p ++ [Symbol.nonterminal r.input] ++ q).map some ++ [none]) =
      (none :: p.map some) ++ some (Symbol.nonterminal r.input) :: (q.map some ++ [none]) := by
    simp
  have e2 : none :: ((p ++ r.output ++ q).map some ++ [none]) =
      (none :: p.map some) ++ (r.output.map some ++ (q.map some ++ [none])) := by
    simp
  rw [e1] at hu
  rw [e2]
  refine isChain_replace (by simp) (by simp) ?_ hu
  fin_cases hr <;>
  · intro a b
    rcases a with _ | (t | n) <;> try cases t
    all_goals try cases n
    all_goals rcases b with _ | (t | n) <;> try cases t
    all_goals try cases n
    all_goals decide

/-- Every sentential form derived from the start symbol satisfies the invariant. -/
theorem formOK_of_derives {v : List Sym}
    (hv : hedGrammar.Derives [Symbol.nonterminal hedGrammar.initial] v) : FormOK v := by
  induction hv with
  | refl => decide
  | tail _ h ih => exact formOK_step h ih

/-- Every string of the language, read as a sentential form, satisfies the invariant. -/
theorem formOK_of_mem {w : List HEDToken} (hw : w ∈ hedGrammar.language) :
    FormOK (w.map Symbol.terminal) :=
  formOK_of_derives ((ContextFreeGrammar.mem_language_iff _ _).1 hw)

/-- The empty string is not a HED string. -/
example : ([] : List HEDToken) ∉ hedGrammar.language := fun h =>
  absurd (formOK_of_mem h) (by decide)

/-- Empty parentheses are not a HED string. -/
example : [HEDToken.lparen, .rparen] ∉ hedGrammar.language := fun h =>
  absurd (formOK_of_mem h) (by decide)

/-- A leading comma is excluded. -/
example : [HEDToken.comma, .tag] ∉ hedGrammar.language := fun h =>
  absurd (formOK_of_mem h) (by decide)

/-- A trailing comma is excluded. -/
example : [HEDToken.tag, .comma] ∉ hedGrammar.language := fun h =>
  absurd (formOK_of_mem h) (by decide)

/-- Consecutive commas are excluded. -/
example : [HEDToken.tag, .comma, .comma, .tag] ∉ hedGrammar.language := fun h =>
  absurd (formOK_of_mem h) (by decide)

/-- A trailing comma inside a group is excluded. -/
example : [HEDToken.lparen, .tag, .comma, .rparen] ∉ hedGrammar.language := fun h =>
  absurd (formOK_of_mem h) (by decide)

end CSLibExtTest.InformationTheory.HEDTagStringGrammar
