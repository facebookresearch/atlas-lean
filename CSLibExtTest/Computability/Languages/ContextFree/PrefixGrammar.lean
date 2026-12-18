/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.PrefixGrammar

/-!
# Tests for prefix grammars and right-linear grammars

Words over `{0,1}` are lists of booleans, `0` being `false` and `1` being `true`.

* The grammar `S → 00S | 11S | 01`, which generates `{00, 11}* 01`, is right-linear and a
  prefix grammar.
* The grammar `S → ε | 0` is right-linear but not a prefix grammar, since `ε` is a prefix of `0`.
* The grammar `S → S0` is not right-linear.
-/

@[expose] public section

open Cslib.Language

namespace CSLibExtTest.Computability.Languages.ContextFree.PrefixGrammar

/-- `S → 00S | 11S | 01`, with the single nonterminal `S` as `()`. -/
abbrev blocks : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal false, .terminal false, .nonterminal ()]⟩,
    ⟨(), [.terminal true, .terminal true, .nonterminal ()]⟩,
    ⟨(), [.terminal false, .terminal true]⟩}

example : IsRightLinear blocks := by
  unfold IsRightLinear
  decide

/-- The words of `{00, 11}* 01`. -/
inductive IsBlockWord : List Bool → Prop
  | base : IsBlockWord [false, true]
  | zeros {w : List Bool} : IsBlockWord w → IsBlockWord (false :: false :: w)
  | ones {w : List Bool} : IsBlockWord w → IsBlockWord (true :: true :: w)

theorem isPrefixFree_isBlockWord : InformationTheory.IsPrefixFree {w | IsBlockWord w} := by
  rintro u hu v hv ⟨t, rfl⟩
  induction hu with
  | base =>
    cases t with
    | nil => rfl
    | cons b t => cases hv
  | zeros _ ih =>
    cases hv with
    | zeros hw => simpa using ih hw
  | ones _ ih =>
    cases hv with
    | ones hw => simpa using ih hw

theorem isValuation_blocks : IsValuation blocks fun _ ↦ {w | IsBlockWord w} := by
  intro r hr w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · obtain ⟨_, rfl, _, ⟨_, rfl, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    simpa using IsBlockWord.zeros hu
  · obtain ⟨_, rfl, _, ⟨_, rfl, _, ⟨u, hu, _, rfl, rfl⟩, rfl⟩, rfl⟩ := hw
    simpa using IsBlockWord.ones hu
  · obtain ⟨_, rfl, _, ⟨_, rfl, _, rfl, rfl⟩, rfl⟩ := hw
    exact IsBlockWord.base

/-- `S → 00S | 11S | 01` is a prefix grammar. -/
theorem isPrefixGrammar_blocks : IsPrefixGrammar blocks := by
  rintro ⟨⟩
  exact isPrefixFree_isBlockWord.anti (language_le_of_valuation isValuation_blocks)

/-- Hence `{00, 11}* 01` is prefix-free. -/
example : InformationTheory.IsPrefixFree blocks.language :=
  isPrefixGrammar_blocks.isPrefixFree_language

/-- `S → ε | 0`. -/
abbrev emptyOrZero : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := {⟨(), []⟩, ⟨(), [.terminal false]⟩}

example : IsRightLinear emptyOrZero := by
  unfold IsRightLinear
  decide

theorem mem_languageFrom_emptyOrZero {r : ContextFreeRule Bool Unit} (hr : r ∈ emptyOrZero.rules)
    {w : List Bool} (hw : r.output = w.map Symbol.terminal) : w ∈ languageFrom emptyOrZero () :=
  mem_languageFrom.2 (ContextFreeGrammar.Produces.single
    ⟨r, hr, hw ▸ ContextFreeRule.Rewrites.input_output⟩)

/-- `S → ε | 0` is not a prefix grammar: `ε` is a proper prefix of `0`. -/
example : ¬IsPrefixGrammar emptyOrZero := by
  intro h
  have hε : [] ∈ languageFrom emptyOrZero () :=
    mem_languageFrom_emptyOrZero (r := ⟨(), []⟩) (by decide) rfl
  have h₀ : [false] ∈ languageFrom emptyOrZero () :=
    mem_languageFrom_emptyOrZero (r := ⟨(), [.terminal false]⟩) (by decide) rfl
  exact absurd (h () [] hε [false] h₀ List.nil_prefix) (by decide)

/-- `S → S0`. -/
abbrev leftRecursive : ContextFreeGrammar Bool where
  NT := Unit
  initial := ()
  rules := {⟨(), [.nonterminal (), .terminal false]⟩}

example : ¬IsRightLinear leftRecursive := by
  unfold IsRightLinear
  decide

end CSLibExtTest.Computability.Languages.ContextFree.PrefixGrammar
