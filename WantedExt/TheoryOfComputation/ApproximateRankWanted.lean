/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Approximate rank lower bounds on randomized communication
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Computability.CommunicationComplexity.ApproxRank
public import MathlibExt.Computability.CommunicationComplexity.Minimax
public import MathlibExt.Computability.CommunicationComplexity.NewmanPrivateCoins

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Computability.CommunicationComplexity.ApproxRankWanted

open MathlibExt.Computability.CommunicationComplexity

/-- **Approximate rank lower bounds on private-coin and randomized communication.** Let `X`
and `Y` be finite, let `F = (-1)^f` for `f : X × Y → {0, 1}`, and let `approxRank F ε` be the
`ε`-approximate rank of `F`.

1. If a private-coin protocol of cost `c` (a deterministic protocol on the parties' inputs
  paired with their private random strings, each drawn uniformly from a nonempty finite set)
  has private error probability (`privateErrorProb`) at most `ε` at every input pair, where
  `0 ≤ ε < 1 / 2`, then `rank_{2ε}(F) ≤ 2^c`.
2. There is an absolute real constant `C₀` such that for `X = Y = {0, 1}^n` with `n ≥ 1` and
  `0 < ε < 1 / 4`, the randomized communication complexity `randComplexity` satisfies
  `R_ε(f) ≥ log₂ rank_{4ε}(F) - log₂(n / ε²) - C₀`. The hypothesis `n ≥ 1` is that of
  Newman's theorem (`newman_private_coins`), and `log₂(n / ε²)` is undefined at `n = 0`.

Remark: Lee and Shraibman conjectured that randomized communication complexity is bounded
above by a polynomial in the logarithm of approximate rank (the log-approximate-rank
conjecture). It is background only, not part of this statement: A. Chattopadhyay,
N. S. Mande and S. Sherif, "The log-approximate-rank conjecture is false", STOC (2019) and
*Journal of the ACM* 67 (2020), refuted it.

Sources: T. Lee and A. Shraibman, "Lower bounds in communication complexity", *Foundations and
Trends in Theoretical Computer Science* 3 (2009), Definition 4.1, Theorem 4.3 and
Conjecture 4.1, for approximate rank, the private-coin bound and the conjecture; I. Newman,
"Private vs. common random bits in communication complexity", *Information Processing
Letters* 39 (1991), 67–71, for the public-to-private conversion; A. Rao and A. Yehudayoff,
*Communication Complexity* (early draft), for the textbook account of both. -/
public theorem_wanted approxRank_of_private_coins :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) (F : X → Y → ℝ),
      (∀ x y, F x y = if f x y then -1 else 1) →
      ∀ (c : ℕ) (ε : ℝ), 0 ≤ ε → ε < 1 / 2 →
      ∀ (RA RB : Type) [Fintype RA] [Fintype RB] [Nonempty RA] [Nonempty RB]
        (p : Protocol (X × RA) (Y × RB)),
      p.depth = c → (∀ x y, (privateErrorProb p f x y : ℝ) ≤ ε) →
      (approxRank F (2 * ε) : ℝ) ≤ 2 ^ c) ∧
    ∃ C₀ : ℝ, ∀ (n : ℕ), 1 ≤ n → ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∀ (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
        (F : (Fin n → Bool) → (Fin n → Bool) → ℝ),
      (∀ x y, F x y = if f x y then -1 else 1) →
      Real.logb 2 (approxRank F (4 * ε)) - Real.logb 2 ((n : ℝ) / ε ^ 2) - C₀ ≤
        (randComplexity f ε : ℝ)

end MathlibExt.Computability.CommunicationComplexity.ApproxRankWanted
