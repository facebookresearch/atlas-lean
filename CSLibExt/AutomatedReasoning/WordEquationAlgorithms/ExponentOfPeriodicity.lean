/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.LengthMinimalWordSolutions
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Exponent of periodicity

The power of a word, the exponent and the letter exponent of periodicity of a word, and the
exponents of periodicity of a word equation over its length-minimal solutions. The declarations
keep the names under which `Cslib.ExponentOfPeriodicityWanted.exponentOfPeriodicity` uses them.

Source: Artur Jeż, [*Recompression: a simple and powerful technique for word equations*,
Definition 5 (§8)](https://arxiv.org/abs/1203.3705v3).
-/

@[expose] public section

set_option autoImplicit false

universe u v

namespace Cslib.ExponentOfPeriodicityWanted

open Cslib.AutomatedReasoning.StringConstraints

/-- **Power of a word.** The `k`-th power of a word: `u` concatenated with itself `k` times. -/
def wordPow {α : Type u} (u : List α) (k : ℕ) : List α :=
  (List.replicate k u).flatten

/-- **Exponent of periodicity of a word.** `per(w)`: the largest `k` such that `u ^ k`
is a factor of `w` for some nonempty word `u`, and `0` for the empty word, which has no
such factor. -/
noncomputable def perWord {α : Type u} (w : List α) : ℕ :=
  sSup ({0} ∪ {k : ℕ | 1 ≤ k ∧ ∃ u : List α, u ≠ [] ∧ List.IsInfix (wordPow u k) w})

/-- **Letter exponent of periodicity of a word.** `per_A(w)`: the largest `k` such that
`a ^ k` is a factor of `w` for some single letter `a`, i.e. the length of the longest
block of equal letters in `w`, and `0` for the empty word. -/
noncomputable def perWordSingle {α : Type u} (w : List α) : ℕ :=
  sSup ({0} ∪ {k : ℕ | 1 ≤ k ∧ ∃ a : α, List.IsInfix (List.replicate k a) w})

/-- **Exponents of periodicity of a word equation.** For a word equation `e`, a number
`per` that is the greatest word exponent `perWord (σ(U))` and a number `perSingle` that
is the greatest `A`-exponent `perWordSingle (σ(U))` over the length-minimal solutions
`σ` of `e`. -/
structure WordEqPeriodicity {α : Type u} {V : Type v} (e : WordEq α V) where
  /-- `per(U = V)`: the largest word exponent over length-minimal solution words. -/
  per : ℕ
  /-- `per` is the maximum of the word exponents of the length-minimal solutions. -/
  per_spec : IsGreatest
    {n : ℕ | ∃ σ, e.IsLengthMinimal σ ∧ perWord (evalWord σ e.lhs) = n} per
  /-- `per_A(U = V)`: the largest `A`-exponent over length-minimal solution words. -/
  perSingle : ℕ
  /-- `perSingle` is the maximum of the `A`-exponents of the length-minimal solutions. -/
  perSingle_spec : IsGreatest
    {n : ℕ | ∃ σ, e.IsLengthMinimal σ ∧ perWordSingle (evalWord σ e.lhs) = n} perSingle

end Cslib.ExponentOfPeriodicityWanted
