/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationTheory.HEDTagStringGrammar

@[expose] public section

/-! Tests for `CSLibExt.InformationTheory.HEDTagStringGrammar`: derivations of a single tag and of
a parenthesized group of two tags, and the token strings of the corresponding syntax trees. -/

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

end CSLibExtTest.InformationTheory.HEDTagStringGrammar
