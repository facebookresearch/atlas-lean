/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PatternOccurrenceMoments
public import Mathlib.Algebra.Polynomial.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.Words.PatternOccurrenceMoments

/-- The weighted autocorrelation polynomial of a word `H` of length `m + 1`. Each matching
prefix and suffix of length `k` contributes a monomial of degree `m + 1 - k`. Its coefficient
is the product of the transition weights `P` from the last letter of the matched prefix through
the remaining letters of `H`. The full overlap contributes the empty product, and no initial
distribution enters the formula. The weights may be arbitrary reals.

Source: M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian
Sequence*, Algorithmica 22 (1998), Definition 2 and equation (4). -/
noncomputable def markovAutocorrelation {V : Type*} [DecidableEq V] {m : ℕ}
    (P : V → V → ℝ) (H : Fin (m + 1) → V) : Polynomial ℝ :=
  ∑ k ∈ autocorrSet H,
    Polynomial.monomial (m + 1 - k)
      (∏ i : Fin m, if k ≤ i.val + 1 then P (H i.castSucc) (H i.succ) else 1)

end MathlibExt.Combinatorics.Words.PatternOccurrenceMoments
