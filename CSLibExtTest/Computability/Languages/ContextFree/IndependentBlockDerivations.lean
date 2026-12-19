/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.IndependentBlockDerivations

/-! # Both live variables and the right branch finishing before the left -/

namespace CSLibExtTest.IndependentBlockDerivations

open IndependentBlocks

-- In the book's mixed derivation, both branches can be live after the first two events.
example : grammar.Generates [.terminal false,.nonterminal (some false),.terminal true,
    .nonterminal (some true)] :=
  scheduled_run [false,true] [false,false,false,true] (by decide) (by decide)

-- A right event can also finish that branch before a left event. Its terminal stays on the
-- right when the left variable takes another step in front of it.
example : grammar.Produces [.nonterminal (some false),.terminal true]
    [.terminal false,.nonterminal (some false),.terminal true] :=
  scheduled_step [true] false [false]

example : [false,true,true,true] ∈ grammar.language := (language_exact _).mpr ⟨0,2,rfl⟩

-- No silent termination: the empty word and either kind of one-sided word are excluded.
example (b : Bool) (k : ℕ) : List.replicate k b ∉ grammar.language := by
  intro hw
  obtain ⟨i,j,he⟩ := (language_exact _).mp hw
  have h₀ : false ∈ List.replicate k b := by rw [he]; simp
  have h₁ : true ∈ List.replicate k b := by rw [he]; simp
  have he₀ := List.eq_of_mem_replicate h₀
  have he₁ := List.eq_of_mem_replicate h₁
  cases b <;> contradiction

end CSLibExtTest.IndependentBlockDerivations
