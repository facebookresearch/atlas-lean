/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Defs

@[expose] public section

namespace Cslib.CombinatoricsOnWords

/-- The number of distinct contiguous substring values of `T` having length `k`. -/
noncomputable def distinctSubstringCount {α : Type*} (T : List α) (k : ℕ) : ℕ :=
  {s : List α | s.IsInfix T ∧ s.length = k}.ncard

/-- **Substring complexity.** For a finite string `T`, the substring complexity is
`δ(T) = max_{k ≥ 1} d_k(T) / k`, where `d_k(T)` counts distinct contiguous substring values
of length `k`. Strings are modeled as finite lists over an arbitrary alphabet. The set of
infix values is finite; repeated or overlapping occurrences contribute only once.

The quotient is rational, and `IsGreatest` requires both attainment and an upper bound over
all positive lengths. No empty substring participates. Lengths exceeding `T.length` have
count zero, so the empty string has complexity zero, attained at any positive length.

Sources: Sofya Raskhodnikova, Dana Ron, Ronitt Rubinfeld, and Adam Smith,
*Sublinear Algorithms for Approximating String Compressibility*, Algorithmica 65(3) (2013);
Tomasz Kociumaka, Gonzalo Navarro, and Nicola Prezza,
*Toward a Definitive Compressibility Measure for Repetitive Sequences*, IEEE Transactions
on Information Theory 69(4) (2023), LATIN (2020), arXiv:1910.02151. -/
def_wanted substringComplexity {α : Type*} (T : List α) :
    {δ : ℚ // IsGreatest
      {r : ℚ | ∃ k : ℕ, 1 ≤ k ∧ r = (distinctSubstringCount T k : ℚ) / (k : ℚ)} δ}

end Cslib.CombinatoricsOnWords
