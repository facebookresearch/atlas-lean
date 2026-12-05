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

/-- **Approximate rank lower bounds on private-coin and randomized communication.** Let
`F = (-1)^f` for `f : X × Y → {0, 1}`, and let `approxRank F ε` be the `ε`-approximate rank
of `F`.

1. If a private-coin protocol of cost `c` (a deterministic protocol on the parties' inputs
  paired with their private random strings) has private error probability
  (`privateErrorProb`) at most `ε < 1 / 2` at every input pair, then `rank_{2ε}(F) ≤ 2^c`:
  the matrix of expected values of `(-1)^output` is a sum, over the at most `2^c` leaves, of
  rank-one matrices, and `|M(x,y) - F(x,y)|` is twice the error probability at `(x, y)`.
2. For `X = Y = {0, 1}^n` with `n ≥ 1` and `0 < ε < 1 / 4`, combining part 1 with Newman's
  theorem (`newman_private_coins`), the randomized communication complexity `randComplexity`
  satisfies `R_ε(f) ≥ log₂ rank_{4ε}(F) - log₂(n / ε²) - C₀`, where `C₀` is the constant of
  Newman's theorem. The hypothesis `n ≥ 1` is Newman's, and `log₂(n / ε²)` is undefined at
  `n = 0`.

Remark: the log-approximate-rank conjecture of Lee and Shraibman asserted a converse up to
polynomial loss (`R_{1/3}(f)` bounded by a polynomial in `log rank_{1/3}(F)`). It is
background only, not part of this statement: A. Chattopadhyay, N. S. Mande and S. Sherif,
"The log-approximate-rank conjecture is false", STOC (2019) and *Journal of the ACM* 67 (2020),
refuted it.

Sources: T. Lee and A. Shraibman, "Lower bounds in communication complexity", *Foundations and
Trends in Theoretical Computer Science* 3 (2009), for approximate rank and the conjecture;
I. Newman, "Private vs. common random bits in communication complexity", *Information
Processing Letters* 39 (1991), 67–71, for the public-to-private conversion; A. Rao and
A. Yehudayoff, *Communication Complexity* (early draft), for the textbook account of both. -/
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
