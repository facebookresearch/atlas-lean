/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.SeedChainExtend

/-!
# Expected runtime and recoverability of k-mer seed-chain-extend

Shaw and Yu's main theorem for `k`-mer seed-chain-extend on random strings, in the model of
`Domains.Biology.ComputationalBiology.SeedChainExtend`: a uniformly random DNA string `S` of
`n + k - 1` letters and a copy `S′` of `m + k - 1` of its letters, from position `p`, with
independent point substitutions at rate `θ`. With `0 < θ < 0.206`, `α = -log₄ (1 - θ)`,
`C > 2 / (1 - 2 α)`, `m = Ω(n^{2 C α + ε})`, `m < n`, `k = ⌈C log₄ n⌉` and gap parameter
`ζ = 1 / (6 g(n))`, every optimal chain has expected extension cost `O(m n^{C α} log n)` and
expected recoverability `1 - O(1 / √m)`, and the expected chaining cost `N log N` is
`O(m n^{-C α} log m)`.

The source takes `k = C log₄ n`; the statement uses its integer ceiling, which changes
`4^k` and `(1 - θ)^k` by at most constant factors. The cost models are those of the source:
extension fills the rectangles between consecutive chained anchors in quadratic time, sorting
and optimal linear-gap chaining take `O(N log N)` time for `N` anchors, and the longer string
`S` is already seeded.

## References

* J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n)
  time through an average-case analysis of the seed-chain-extend heuristic", Genome Research
  33(7) (2023), doi:10.1101/gr.277637.122: Results ("Theoretical results"), Theorem 1, and
  Methods ("Proof of nonsketched main result").
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.SeedChainExtendWanted

open Filter MeasureTheory
open Domains.Biology.ComputationalBiology.SeedChainExtend

/-- **Expected runtime and recoverability of k-mer seed-chain-extend.** Let `0 < θ < 0.206`,
`α = mutationExponent θ = -log₄ (1 - θ)`, `C > 2 / (1 - 2 α)` and `ε > 0`, and let `m n` and
`p n` satisfy, for some `c > 0`, eventually `m n ≥ c n^{2 C α + ε}` and `m n < n`, and always
`p n + m n ≤ n`. Under `law 4 θ n (m n) k (p n)` with `k = seedLength C n = ⌈C log₄ n⌉`, there
is `K` such that, for all large `n` and every map `opt` that chooses for each pair of strings an
optimal chain for the gap parameter `ζ = gapParameter C θ n = 1 / (6 g(n))`:

* the expected extension cost `∑ G_ℓ G′_ℓ` of `opt` is at most `K m n^{C α} log n`;
* the expected chaining cost `N log N` is at most `K m n^{-C α} log m`;
* the expected recoverability of `opt` is at least `1 - K / √m`.

Source: J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost
O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", Genome
Research 33(7) (2023), Results, "Theoretical results", Theorem 1. -/
theorem_wanted expected_runtime_recoverability {θ C ε : ℝ} (hθ₀ : 0 < θ) (hθ : θ < 0.206)
    (hC : 2 / (1 - 2 * mutationExponent θ) < C) (hε : 0 < ε) (m p : ℕ → ℕ)
    (hm : ∃ c > 0, ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ (2 * C * mutationExponent θ + ε) ≤ m n)
    (hmn : ∀ᶠ n : ℕ in atTop, m n < n) (hp : ∀ n, p n + m n ≤ n) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, ∀ opt : Sample 4 n (m n) (seedLength C n) → List (ℕ × ℕ),
      (∀ ω, IsOptimalChain (seedLength C n) (List.ofFn ω.1) (List.ofFn ω.2)
        (gapParameter C θ n) (opt ω)) →
      ∫ ω, (extensionCost (seedLength C n) (opt ω) : ℝ)
          ∂law 4 θ n (m n) (seedLength C n) (p n) ≤
        K * m n * (n : ℝ) ^ (C * mutationExponent θ) * Real.log n ∧
      ∫ ω, chainingCost (numAnchors (seedLength C n) (List.ofFn ω.1) (List.ofFn ω.2))
          ∂law 4 θ n (m n) (seedLength C n) (p n) ≤
        K * m n * (n : ℝ) ^ (-(C * mutationExponent θ)) * Real.log (m n) ∧
      1 - K / Real.sqrt (m n) ≤
        ∫ ω, recoverability (seedLength C n) (p n) (m n + seedLength C n - 1) (opt ω)
          ∂law 4 θ n (m n) (seedLength C n) (p n)

end WantedExt.Biology.ComputationalBiology.SeedChainExtendWanted
