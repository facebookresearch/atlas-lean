/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Approximate rank and the log-approximate-rank conjecture
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import MathlibExt.Computability.CommunicationComplexity.Randomized
public import MathlibExt.Computability.CommunicationComplexity.NewmanPrivateCoins

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Computability.CommunicationComplexity.ApproxRankWanted

open MathlibExt.Computability.CommunicationComplexity

/-- **Epsilon-approximate rank of a sign matrix.** For `F : X → Y → ℝ` with entries `±1`
and `0 ≤ ε < 1`, `approxRank F ε` is the least rank of a real matrix `M : X → Y → ℝ`
with `|M x y - F x y| ≤ ε` for every `x, y` (T. Lee and A. Shraibman, "Lower bounds in
communication complexity", *Foundations and Trends in Theoretical Computer Science* 3
(2009)). The finiteness hypotheses on `X` and `Y` are the source's standing matrix
setting: `Matrix.rank` needs finite columns. -/
noncomputable def approxRank {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → ℝ)
    (ε : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ M : Matrix X Y ℝ, M.rank = r ∧ ∀ x y, |M x y - F x y| ≤ ε}

/-- **Public-coin randomized communication complexity with error `ε`.** `randCommComplexity f ε`
is the least cost of a public-coin protocol (`PublicCoinProtocol`, with a nonempty finite
set of shared random strings) computing `f : {0, 1}^n × {0, 1}^n → {0, 1}` whose error
probability (`PublicCoinProtocol.errorProb`) is at most `ε` on every input pair; it is the
`R^{cc}_ε(f)` of T. Lee and A. Shraibman, "Lower bounds in communication complexity",
*Foundations and Trends in Theoretical Computer Science* 3 (2009). -/
noncomputable def randCommComplexity {n : ℕ}
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (ε : ℝ) : ℕ :=
  sInf {c : ℕ | ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
    (P : PublicCoinProtocol (Fin n → Bool) (Fin n → Bool) R),
    P.cost = c ∧ ∀ x y, (P.errorProb f x y : ℝ) ≤ ε}

/-- **Approximate rank from private coins, hence a public-coin lower bound via Newman's
theorem.** Let `F = (-1)^f` for `f : X × Y → {0, 1}`. If a private-coin protocol of cost
`c` (a deterministic protocol on the parties' inputs paired with their private random
strings) has private error probability (`privateErrorProb`) at most `ε < 1 / 2` at every
input pair, then `rank_{2ε}(F) ≤ 2^c`: the matrix of expected values of `(-1)^output` is a
sum, over the at most `2^c` leaves, of rank-one matrices, and `|M(x,y) - F(x,y)|` is twice
the error probability at `(x, y)`. Combined with Newman's theorem
(`newman_private_coins`), for `X = Y = {0, 1}^n` and `0 < ε < 1 / 4` the public-coin
randomized communication complexity satisfies `R^{cc}_ε(f) ≥ log₂ rank_{4ε}(F) -
log₂(n / ε²) - C₀`, where `C₀` is the constant of Newman's theorem (the `1 ≤ n`
hypothesis is Newman's, supplied here). The log-approximate-rank conjecture of Lee and
Shraibman asserted the converse up to polynomial loss (`R^{cc}_{1/3}(f)` bounded by a
polynomial in `log rank_{1/3}(F)`); it is recorded here as background only, since
A. Chattopadhyay, N. S. Mande and S. Sherif, "The log-approximate-rank conjecture is
false", STOC (2019) and *Journal of the ACM* 67 (2020), refuted it.

Sources: T. Lee and A. Shraibman (2009) for approximate rank and the conjecture;
I. Newman, "Private vs. common random bits in communication complexity",
*Information Processing Letters* 39 (1991), 67–71, for the public-to-private
conversion; A. Rao and A. Yehudayoff, *Communication Complexity* (early draft),
for the textbook account of both. -/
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
        (randCommComplexity f ε : ℝ)

end MathlibExt.Computability.CommunicationComplexity.ApproxRankWanted
