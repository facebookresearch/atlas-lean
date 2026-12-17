/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.ContextFreeGrammar

/-!
# The context-free grammar of HED tag strings

A HED string is a comma-separated list of HED tags and tag groups, and a tag group is such a list
enclosed in parentheses; groups nest to any depth, parentheses are matched, and empty
parentheses, repeated commas and leading or trailing commas are invalid. Over the lexed token
alphabet of parentheses, commas and tag tokens, these strings are modeled by the factored
context-free grammar

`S → I E'`, `E → I E'`, `E' → , I E' | ε`, `I → TAG | ( E )`,

whose start symbol `S` generates top-level event annotations and whose nonterminal `E` generates
the contents of a parenthesized group. The abstract syntax trees have two sorts: items, which are
atomic tags or nonempty parenthesized groups of items, and top-level event annotations, nonempty
lists of items.

## Main definitions

* `HEDToken`: the lexed token alphabet.
* `HEDNonterminal`, `hedGrammar`: the nonterminals and the grammar.
* `HEDItem`, `HEDEvent`: the abstract syntax trees.
* `HEDItem.tokens`, `HEDEvent.tokens`: the token string of a syntax tree.

## References

* [HED Working Group, *HED Specification* (§3.2.7, §3.2.7.1, §3.2.7.3)][hedspec2024v330]
* [K. Robbins, D. Truong, S. Appelhoff, A. Delorme and S. Makeig, *Capturing the nature of events
  and event context using hierarchical event descriptors (HED)* (§2.1)][robbins2021capturing]
-/

@[expose] public section

namespace InformationTheory.HED

/-- The lexed token alphabet of HED tag strings: an opening parenthesis, a closing parenthesis, a
comma, and the token `tag` standing for one tag token, a nonempty slash-separated tag, value or
extension containing no parentheses or commas.

Source: introduced here, to formalize the tags, values and extensions of [HED Working Group,
*HED Specification* (§3.2.2, §3.2.4, §3.2.5, §3.2.7)][hedspec2024v330]. -/
inductive HEDToken
  | lparen
  | rparen
  | comma
  | tag
  deriving DecidableEq

/-- The nonterminals of the HED tag-string grammar: the start symbol `S` of a top-level event
annotation, `E` for the contents of a parenthesized group, `ETail` (written `E'`) for a possibly
empty sequence of comma-preceded items, and `I` for one item.

Source: introduced here, to formalize the HED strings and tag groups of [HED Working Group,
*HED Specification* (§3.2.7)][hedspec2024v330]. -/
inductive HEDNonterminal
  | S
  | E
  | ETail
  | I
  deriving DecidableEq

open HEDNonterminal in
/-- The HED tag-string grammar over the lexed token alphabet, with start symbol `S` and the
productions `S → I E'`, `E → I E'`, `E' → , I E'`, `E' → ε`, `I → TAG` and `I → ( E )`.

Source: introduced here, to formalize the HED strings and tag groups of [HED Working Group,
*HED Specification* (§3.2.7, §3.2.7.1, §3.2.7.3)][hedspec2024v330]. -/
def hedGrammar : ContextFreeGrammar HEDToken where
  NT := HEDNonterminal
  initial := S
  rules :=
    { ⟨S, [.nonterminal I, .nonterminal ETail]⟩,
      ⟨E, [.nonterminal I, .nonterminal ETail]⟩,
      ⟨ETail, [.terminal .comma, .nonterminal I, .nonterminal ETail]⟩,
      ⟨ETail, []⟩,
      ⟨I, [.terminal .tag]⟩,
      ⟨I, [.terminal .lparen, .nonterminal E, .terminal .rparen]⟩ }

/-- An item of a HED abstract syntax tree, with tags of type `τ`: an atomic tag `Atom(t)`, or a
parenthesized tag group `Group(c₁, …, cₘ)` with `m ≥ 1` items, written `group c₁ [c₂, …, cₘ]`.
The items of a group keep their written order, which the specification treats as immaterial.

Source: [HED Working Group, *HED Specification* (§3.2.7)][hedspec2024v330]. -/
inductive HEDItem (τ : Type*)
  | atom (t : τ)
  | group (first : HEDItem τ) (rest : List (HEDItem τ))

/-- A top-level HED event annotation with tags of type `τ`: `Event(i₁, …, iₖ)` with `k ≥ 1`
items, given by its first item and the list of the others, in their written order, which the
specification treats as immaterial.

Source: introduced here (the condition `k ≥ 1` included), to formalize the HED strings of
[HED Working Group, *HED Specification* (§3.2.7, §3.2.7.1)][hedspec2024v330]. -/
structure HEDEvent (τ : Type*) where
  /-- The first item of the annotation. -/
  first : HEDItem τ
  /-- The other items of the annotation, in order. -/
  rest : List (HEDItem τ)

variable {τ : Type*}

mutual

/-- The token string of an item: `tag` for an atomic tag, and for a group the opening
parenthesis, the token strings of its items separated by commas, and the closing parenthesis.

Source: introduced here, to relate the syntax trees to the strings of [HED Working Group,
*HED Specification* (§3.2.7)][hedspec2024v330]. -/
def HEDItem.tokens : HEDItem τ → List HEDToken
  | .atom _ => [.tag]
  | .group c cs => .lparen :: (c.tokens ++ HEDItem.tailTokens cs) ++ [.rparen]

/-- The token string of a list of items, each preceded by a comma.

Source: introduced here, to relate the syntax trees to the strings of [HED Working Group,
*HED Specification* (§3.2.7)][hedspec2024v330]. -/
def HEDItem.tailTokens : List (HEDItem τ) → List HEDToken
  | [] => []
  | c :: cs => .comma :: (c.tokens ++ HEDItem.tailTokens cs)

end

/-- The token string of a top-level event annotation: the token strings of its items separated
by commas.

Source: introduced here, to relate the syntax trees to the strings of [HED Working Group,
*HED Specification* (§3.2.7)][hedspec2024v330]. -/
def HEDEvent.tokens (e : HEDEvent τ) : List HEDToken :=
  e.first.tokens ++ HEDItem.tailTokens e.rest

end InformationTheory.HED
