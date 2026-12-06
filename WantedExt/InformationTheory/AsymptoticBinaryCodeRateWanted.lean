/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate

/-!
# Asymptotic binary code rate and the classical first comparison rate
-/

public section

namespace MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate

/-- **Asymptotic binary code rate and the classical first comparison rate.**
`codeNumber n d` is the largest cardinality of a set of length-`n` Boolean words whose
distinct pairs have Hamming distance at least `d`. For real `δ`, `binaryRate δ` is the
limsup of `log₂ A(n, ⌈δ n⌉₊) / n`, using the natural ceiling. For `0 < δ < 1/2`,
`classicalRate δ` is binary entropy in bits at `u = 1/2 - √(δ(1-δ))`, with
`0 log₂ 0 = 0` as supplied by the total real logarithm. These specifications reuse the
existing code number and rates.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
[`ComparatorChallenges/B_BinaryCodes.lean`, lines 11–53](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L11-L53). -/
theorem_wanted asymptotic_binary_code_rate_and_classical_rate :
    (∀ n d : ℕ,
      IsGreatest {m | ∃ C : Finset (Fin n → Bool),
        (C : Set (Fin n → Bool)).Pairwise (fun x y ↦ d ≤ hammingDist x y) ∧ C.card = m}
        (codeNumber n d)) ∧
    (∀ δ : ℝ,
      binaryRate δ = Filter.limsup (fun n : ℕ ↦
        Real.logb 2 (codeNumber n (Nat.ceil (δ * (n : ℝ))) : ℝ) / (n : ℝ))
        Filter.atTop) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      let u : ℝ := 1 / 2 - Real.sqrt (δ * (1 - δ))
      classicalRate δ = -(u * Real.logb 2 u) - (1 - u) * Real.logb 2 (1 - u))

end MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate
