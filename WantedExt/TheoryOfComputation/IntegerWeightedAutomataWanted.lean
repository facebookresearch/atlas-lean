/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Range

@[expose] public section

namespace Cslib.Automata.IntegerWeightedAutomataWanted

variable {Q A : Type*}

/-- **Runs of an integer weighted automaton.** For a transition relation
`σ : Q → A → Q → ℤ → Prop` and an initial state `q₀`, a run on an infinite word
`w : ℕ → A` is a state sequence `q : ℕ → Q` with weights `z : ℕ → ℤ` such that `q 0 = q₀`
and `σ (q j) (w j) (q (j + 1)) (z j)` for every `j`. -/
def IsRun (σ : Q → A → Q → ℤ → Prop) (q₀ : Q) (w : ℕ → A) (q : ℕ → Q) (z : ℕ → ℤ) :
    Prop :=
  q 0 = q₀ ∧ ∀ j, σ (q j) (w j) (q (j + 1)) (z j)

/-- **Prefix weight.** The weight of the prefix through transition `n` of a run with
weights `z` is `z 0 + ⋯ + z n`. -/
def prefixWeight (z : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map z).sum

/-- **Reversed prefix weight.** The weight of the reversed prefix through transition `n`
of a run with weights `z`: the sum of `z n, …, z 0`, in that order. -/
def reversePrefixWeight (z : ℕ → ℤ) (n : ℕ) : ℤ :=
  ((List.range (n + 1)).map z).reverse.sum

/-- **Integer weighted automata on infinite words.** The language of the integer weighted
automaton with transition relation `σ`, initial state `q₀` and final states `F`: an
infinite word `w : ℕ → A` is accepted when some run `(q, z)` on `w` has a prefix through
some transition `n` with weight `z 0 + ⋯ + z n = 0` that reaches a final state
`q (n + 1) ∈ F`.

Source: Vesa Halava, Tero Harju, Reino Niskanen and Igor Potapov,
"Weighted automata on infinite words in the context of Attacker–Defender games",
Information and Computation 255 (2017), 27–44, Section 2 of arXiv:1411.4796v3,
https://arxiv.org/abs/1411.4796v3; https://doi.org/10.1016/j.ic.2017.05.001. -/
def language (σ : Q → A → Q → ℤ → Prop) (q₀ : Q) (F : Set Q) : Set (ℕ → A) :=
  {w | ∃ q z, IsRun σ q₀ w q z ∧ ∃ n, prefixWeight z n = 0 ∧ q (n + 1) ∈ F}

/-- **Reverse acceptance.** The reverse language of the integer weighted automaton with
transition relation `σ`, initial state `q₀` and final states `F`: an infinite word `w` is
accepted when some run `(q, z)` on `w` has a prefix through some transition `n` whose
reversed prefix weight `reversePrefixWeight z n` is `0` and which reaches a final state
`q (n + 1) ∈ F`. -/
def reverseLanguage (σ : Q → A → Q → ℤ → Prop) (q₀ : Q) (F : Set Q) : Set (ℕ → A) :=
  {w | ∃ q z, IsRun σ q₀ w q z ∧ ∃ n, reversePrefixWeight z n = 0 ∧ q (n + 1) ∈ F}

/-- **Universality.** The integer weighted automaton with transition relation `σ`, initial
state `q₀` and final states `F` is universal when its language
`language σ q₀ F` is the set of all infinite words. -/
def IsUniversal (σ : Q → A → Q → ℤ → Prop) (q₀ : Q) (F : Set Q) : Prop :=
  language σ q₀ F = Set.univ

end Cslib.Automata.IntegerWeightedAutomataWanted
