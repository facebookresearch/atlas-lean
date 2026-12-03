/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Range

@[expose] public section

namespace Cslib.Automata.IntegerWeightedAutomataWanted

/-- Infinite runs, prefix weights and endpoints, accepted languages, and universality
for an integer weighted transition relation. -/
structure IntegerWeightedAutomatonSemantics (Q A : Type*)
    (σ : Q → A → Q → ℤ → Prop) (q₀ : Q) (F : Set Q) where
  run : (ℕ → A) → (ℕ → Q) → (ℕ → ℤ) → Prop
  run_iff : ∀ w q z, run w q z ↔
    q 0 = q₀ ∧ ∀ j, σ (q j) (w j) (q (j + 1)) (z j)
  prefixWeight : (ℕ → ℤ) → ℕ → ℤ
  prefixWeight_eq : ∀ z n, prefixWeight z n = ((List.range (n + 1)).map z).sum
  reaches : (ℕ → Q) → ℕ → Q
  reaches_eq : ∀ q n, reaches q n = q (n + 1)
  reversePrefixWeight : (ℕ → ℤ) → ℕ → ℤ
  reversePrefixWeight_eq : ∀ z n,
    reversePrefixWeight z n = ((List.range (n + 1)).map z).reverse.sum
  language : Set (ℕ → A)
  mem_language_iff : ∀ w, w ∈ language ↔
    ∃ q z, run w q z ∧ ∃ n, prefixWeight z n = 0 ∧ reaches q n ∈ F
  reverseLanguage : Set (ℕ → A)
  mem_reverseLanguage_iff : ∀ w, w ∈ reverseLanguage ↔
    ∃ q z, run w q z ∧ ∃ n, reversePrefixWeight z n = 0 ∧ reaches q n ∈ F
  universal : Prop
  universal_iff : universal ↔ language = Set.univ

/-- **Integer weighted automata on infinite words.** For finite states and a finite
alphabet, a complete nondeterministic integer weighted transition relation, one initial
state, and a set of final states, give its infinite-run semantics. A prefix through
transition `n` has weight `z 0 + ⋯ + z n` and reaches state `q (n + 1)`. An infinite
word is accepted exactly when some compatible infinite run has such a prefix of weight
zero reaching a final state. Reverse acceptance sums the reversed prefix and checks the
same reached state. Universality asks whether every infinite word is accepted.

Source: Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov,
"Weighted automata on infinite words in the context of Attacker–Defender games",
Information and Computation 255 (2017), 27–44, Section 2 of arXiv:1411.4796v3,
https://arxiv.org/abs/1411.4796v3; https://doi.org/10.1016/j.ic.2017.05.001. -/
public def_wanted integerWeightedAutomatonSemantics (Q A : Type*) [Finite Q] [Finite A]
    (σ : Q → A → Q → ℤ → Prop) (q₀ : Q) (F : Set Q)
    (complete : ∀ q a, ∃ q' z, σ q a q' z) :
    IntegerWeightedAutomatonSemantics Q A σ q₀ F

end Cslib.Automata.IntegerWeightedAutomataWanted
