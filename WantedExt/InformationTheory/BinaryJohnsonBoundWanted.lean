/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Analysis.Real.Sqrt

/-!
# Binary Johnson bound in sign-correlation form
-/

@[expose] public section

namespace MathlibExt.InformationTheory.BinaryJohnsonBoundWanted

/-- **Binary Johnson bound in sign-correlation form.** Bits `false` and `true` represent
`0` and `1`, with signs `1` and `-1`, so the correlation is `n - 2 * hammingDist f g`.
For a nonempty finite set of distinct binary words of length `n ≥ 1`, pairwise correlations
at most `β * n` and correlations with a centre at least `α * n`, where `α ≥ 0`, imply,
when `β < α ^ 2`, `s ≤ (1 - β) / (α ^ 2 - β)`.

In particular, if a binary encoder has relative distance at least `1 / 2 - ε`, then every
word has at most `1 / (2 * δ ^ 2)` distinct codewords within relative distance `1 / 2 - δ`,
where `0 ≤ ε`, `0 < δ`, and `Real.sqrt ε ≤ δ`. Codewords are counted in the image of the
encoder. The positive-`δ` condition makes the reciprocal bound meaningful.

Sources: V. Guruswami, *Algorithmic Results in List Decoding* (2006), Section 3.1,
Theorem 3.1 and Corollary 3.2, binary case; S. Arora and B. Barak, *Computational Complexity:
A Modern Approach* (2009), January 2007 web draft, Section 17.7, Theorem 17.26. -/
theorem_wanted binaryJohnsonBound (n : ℕ) (hn : 1 ≤ n) :
    (∀ (S : Finset (Fin n → Bool)) (w : Fin n → Bool) (α β : ℝ)
      (hS : S.Nonempty) (hα : 0 ≤ α)
      (hpair : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ →
        (n : ℝ) - 2 * (hammingDist c₁ c₂ : ℝ) ≤ β * (n : ℝ))
      (hcentre : ∀ c ∈ S, α * (n : ℝ) ≤ (n : ℝ) - 2 * (hammingDist c w : ℝ))
      (hgap : β < α ^ 2),
      (S.card : ℝ) ≤ (1 - β) / (α ^ 2 - β)) ∧
    (∀ (k : ℕ) (E : (Fin k → Bool) → (Fin n → Bool)) (ε δ : ℝ)
      (hε : 0 ≤ ε) (hδ : 0 < δ) (hδε : Real.sqrt ε ≤ δ)
      (hdist : ∀ x y : Fin k → Bool, E x ≠ E y →
        (1 / 2 - ε) * (n : ℝ) ≤ (hammingDist (E x) (E y) : ℝ))
      (w : Fin n → Bool),
      (((Finset.univ.image E).filter fun c =>
        (hammingDist c w : ℝ) ≤ (1 / 2 - δ) * (n : ℝ)).card : ℝ) ≤
          1 / (2 * δ ^ 2))

end MathlibExt.InformationTheory.BinaryJohnsonBoundWanted
