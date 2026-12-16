/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Mechanism equivalence under directed search

Homogeneous sellers each own one unit of a good that every buyer values at `1`, and meet buyers
through a meeting technology: at buyer–seller ratio `λ`, a seller meets exactly `n` buyers with
probability `P_n(λ)`, and a buyer is in a meeting with exactly `n` buyers with probability
`Q_n(λ)`. A selling mechanism gives, in a meeting with `n` buyers, an expected payoff `π_n` to the
seller and `u_n` to each buyer, splitting at most the surplus `1`; a full-trade mechanism splits
all of it. Every full-trade mechanism earns the seller `1 - P_0(λ) - λ U`, where `U` is the
expected payoff it gives each buyer, and two full-trade mechanisms that give buyers the same
payoff give the seller the same payoff.

## Main definitions

* `MeetingTechnology`: the probabilities `P_n` and `Q_n` with the source's conditions.
* `Mechanism` and `Mechanism.IsFullTrade`: selling mechanisms and full-trade mechanisms.
* `MeetingTechnology.sellerPayoff` and `MeetingTechnology.buyerPayoff`: the expected payoffs
  `Π(m, λ)` and `U(m, λ)`.

## Main results

* `MeetingTechnology.sellerPayoff_eq_of_isFullTrade`: the revenue identity and the equivalence of
  full-trade mechanisms.

The other declaration is a helper with a `--` comment: `MeetingTechnology.Q_zero_eq`, the
probability that a buyer meets no seller.

## Implementation notes

The buyer–seller ratio is written `ℓ` in Lean. The probabilities `P n ℓ` and `Q n ℓ` are
functions of the ratio on all of `ℝ`, with the conditions required for `ℓ > 0`, as on the page.
The probability `Q 0 ℓ` that a buyer meets no seller is part of the data, with the condition that
`Q · ℓ` sums to `1`, which makes it `1 - ∑_{n ≥ 1} Q n ℓ`. The expected payoffs are `tsum`s over
`n ≥ 1`, indexed by `n + 1`; a `tsum` of a divergent series is `0`, so the results assume the
absolute convergence that the page assumes, which for real series is summability.

## References

* J. Eeckhout and P. Kircher, *Sorting versus screening: Search frictions and competing
  mechanisms*, Journal of Economic Theory 145(4) (2010), 1354–1385, read as posted by CREI:
  Sections 2.1 and 2.2, Proposition 1 and its proof.
-/

@[expose] public section

open Set Finset

namespace MathlibExt.Economics.MechanismEquivalence

/-- **Meeting technology.** In a market with buyer–seller ratio $\lambda > 0$, a seller meets
exactly $n$ buyers with probability $P_n(\lambda)$ ($n = 0, 1, 2, \dots$), and a buyer is in a
meeting with exactly $n$ buyers (himself included) with probability $Q_n(\lambda)$ ($n \ge 1$),
where $Q_0(\lambda) = 1 - \sum_{n \ge 1} Q_n(\lambda)$ is the probability that he meets no
seller. The $P_n(\lambda)$ are nonnegative and sum to $1$, and the $Q_n(\lambda)$ are
nonnegative and sum to $1$. A meeting technology satisfies, for every $\lambda > 0$:
- the consistency condition $n P_n(\lambda) = \lambda Q_n(\lambda)$ for $n \ge 1$;
- $0 < P_0(\lambda) < 1$;
- each $P_n$ is twice differentiable on $(0, \infty)$;
- the first-order stochastic dominance conditions $P_0'(\lambda) < 0$ and
  $\sum_{n = 0}^{N} P_n'(\lambda) \le 0$ for every $N$;
- $P_0$ is strictly convex on $(0, \infty)$.

Source: introduced here, for the meeting technologies of J. Eeckhout and P. Kircher, "Sorting
versus screening: Search frictions and competing mechanisms", *Journal of Economic Theory* 145(4)
(2010), 1354–1385, read as posted by CREI: Section 2.1, the meetings, the consistency
condition (1), the first-order stochastic dominance conditions (2) and the convexity
condition (3), which is stated there with also a first-order stochastic dominance condition on
the $Q_n$ and with $P_0$ strictly convex on $[0, \infty)$. -/
structure MeetingTechnology where
  /-- `P n ℓ`: the probability that a seller meets exactly `n` buyers at ratio `ℓ`. -/
  P : ℕ → ℝ → ℝ
  /-- `Q n ℓ`: the probability that a buyer is in a meeting with exactly `n` buyers at ratio `ℓ`,
  and `Q 0 ℓ` the probability that he meets no seller. -/
  Q : ℕ → ℝ → ℝ
  /-- The `P n ℓ` are nonnegative. -/
  P_nonneg : ∀ ℓ : ℝ, 0 < ℓ → ∀ n, 0 ≤ P n ℓ
  /-- The `P n ℓ` sum to `1`. -/
  hasSum_P : ∀ ℓ : ℝ, 0 < ℓ → HasSum (fun n => P n ℓ) 1
  /-- The `Q n ℓ` are nonnegative. -/
  Q_nonneg : ∀ ℓ : ℝ, 0 < ℓ → ∀ n, 0 ≤ Q n ℓ
  /-- The `Q n ℓ` sum to `1`. -/
  hasSum_Q : ∀ ℓ : ℝ, 0 < ℓ → HasSum (fun n => Q n ℓ) 1
  /-- The consistency condition `n P n ℓ = ℓ Q n ℓ` for `n ≥ 1`. -/
  consistency : ∀ ℓ : ℝ, 0 < ℓ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) * P n ℓ = ℓ * Q n ℓ
  /-- `0 < P 0 ℓ < 1`. -/
  P_zero_mem : ∀ ℓ : ℝ, 0 < ℓ → P 0 ℓ ∈ Ioo (0 : ℝ) 1
  /-- Each `P n` is differentiable on `(0, ∞)`. -/
  differentiableOn_P : ∀ n, DifferentiableOn ℝ (P n) (Ioi 0)
  /-- Each `P n` has a differentiable derivative on `(0, ∞)`. -/
  differentiableOn_deriv_P : ∀ n, DifferentiableOn ℝ (deriv (P n)) (Ioi 0)
  /-- `P 0` is strictly decreasing to first order. -/
  deriv_P_zero_neg : ∀ ℓ : ℝ, 0 < ℓ → deriv (P 0) ℓ < 0
  /-- The probability of meeting at most `N` buyers does not increase to first order. -/
  sum_deriv_P_nonpos : ∀ ℓ : ℝ, 0 < ℓ → ∀ N, ∑ n ∈ range (N + 1), deriv (P n) ℓ ≤ 0
  /-- `P 0` is strictly convex on `(0, ∞)`. -/
  strictConvexOn_P_zero : StrictConvexOn ℝ (Ioi 0) (P 0)

/-- **Selling mechanism.** A seller owns one unit of a good that every buyer values at $1$; a
trade at transfer $t$ gives the buyer $1 - t$ and the seller $t$, and no trade gives both $0$. A
selling mechanism $m$ specifies, for each number $n \ge 1$ of buyers who meet the seller, an
expected payoff $\pi^m_n$ for the seller and an expected payoff $u^m_n$ for each of the $n$
buyers, with $\pi^m_n + n u^m_n \le 1$.

Source: J. Eeckhout and P. Kircher, "Sorting versus screening: Search frictions and competing
mechanisms", *Journal of Economic Theory* 145(4) (2010), 1354–1385, read as posted by CREI:
Section 2.1, the model and the mechanisms, with the valuation normalized to $1$ as in
Section 2.2. -/
structure Mechanism where
  /-- `seller n`: the seller's expected payoff in a meeting with `n` buyers. -/
  seller : ℕ → ℝ
  /-- `buyer n`: each buyer's expected payoff in a meeting with `n` buyers. -/
  buyer : ℕ → ℝ
  /-- The payoffs split at most the surplus `1`. -/
  feasible : ∀ n : ℕ, 1 ≤ n → seller n + n * buyer n ≤ 1

/-- **Full-trade mechanism.** A selling mechanism $m$, which gives the seller $\pi^m_n$ and each
of the $n$ buyers $u^m_n$ in a meeting with $n \ge 1$ buyers, is a full-trade mechanism if
$\pi^m_n + n u^m_n = 1$ for every $n \ge 1$.

Source: J. Eeckhout and P. Kircher, "Sorting versus screening: Search frictions and competing
mechanisms", *Journal of Economic Theory* 145(4) (2010), 1354–1385, read as posted by CREI:
Section 2.2, before Lemma 1. -/
def Mechanism.IsFullTrade (m : Mechanism) : Prop :=
  ∀ n : ℕ, 1 ≤ n → m.seller n + n * m.buyer n = 1

namespace MeetingTechnology

/-- **Seller's expected payoff.** With a meeting technology in which a seller meets exactly $n$
buyers with probability $P_n(\lambda)$ at buyer–seller ratio $\lambda$, the seller's expected
payoff from a selling mechanism $m$, which gives the seller $\pi^m_n$ in a meeting with $n \ge 1$
buyers, is $\Pi(m, \lambda) = \sum_{n \ge 1} P_n(\lambda)\, \pi^m_n$, for a series that converges
absolutely.

Source: J. Eeckhout and P. Kircher, "Sorting versus screening: Search frictions and competing
mechanisms", *Journal of Economic Theory* 145(4) (2010), 1354–1385, read as posted by CREI:
Section 2.2, before Proposition 1. -/
noncomputable def sellerPayoff (M : MeetingTechnology) (m : Mechanism) (ℓ : ℝ) : ℝ :=
  ∑' n : ℕ, M.P (n + 1) ℓ * m.seller (n + 1)

/-- **Buyer's expected payoff.** With a meeting technology in which a buyer is in a meeting with
exactly $n$ buyers with probability $Q_n(\lambda)$ at buyer–seller ratio $\lambda$, each buyer's
expected payoff from a selling mechanism $m$, which gives each buyer $u^m_n$ in a meeting with
$n \ge 1$ buyers, is $U(m, \lambda) = \sum_{n \ge 1} Q_n(\lambda)\, u^m_n$, for a series that
converges absolutely.

Source: J. Eeckhout and P. Kircher, "Sorting versus screening: Search frictions and competing
mechanisms", *Journal of Economic Theory* 145(4) (2010), 1354–1385, read as posted by CREI:
Section 2.2, before Proposition 1. -/
noncomputable def buyerPayoff (M : MeetingTechnology) (m : Mechanism) (ℓ : ℝ) : ℝ :=
  ∑' n : ℕ, M.Q (n + 1) ℓ * m.buyer (n + 1)

variable (M : MeetingTechnology)

-- The probability that a buyer meets no seller is `Q_0(λ) = 1 - ∑_{n ≥ 1} Q_n(λ)`.
theorem Q_zero_eq {ℓ : ℝ} (hℓ : 0 < ℓ) : M.Q 0 ℓ = 1 - ∑' n : ℕ, M.Q (n + 1) ℓ := by
  have h := (hasSum_nat_add_iff' 1).mpr (M.hasSum_Q ℓ hℓ)
  rw [h.tsum_eq, sum_range_one]
  ring

/-- **Full-trade mechanisms that give buyers the same utility give the seller the same
revenue.** With a meeting technology, fix a buyer–seller ratio $\lambda > 0$. For every full-trade
mechanism $m$, $\Pi(m, \lambda) = 1 - P_0(\lambda) - \lambda\, U(m, \lambda)$. Any two full-trade
mechanisms $m$ and $m'$ with $U(m', \lambda) = U(m, \lambda)$ give the seller the same expected
payoff, $\Pi(m', \lambda) = \Pi(m, \lambda)$.

Here a meeting technology gives the probability $P_n(\lambda)$ that a seller meets exactly $n$
buyers and the probability $Q_n(\lambda)$ that a buyer is in a meeting with exactly $n$ buyers,
with $n P_n(\lambda) = \lambda Q_n(\lambda)$ for $n \ge 1$. A full-trade mechanism $m$ gives, in
a meeting with $n \ge 1$ buyers, the seller $\pi^m_n$ and each buyer $u^m_n$, with
$\pi^m_n + n u^m_n = 1$. The seller's and each buyer's expected payoffs are
$\Pi(m, \lambda) = \sum_{n \ge 1} P_n(\lambda)\, \pi^m_n$ and
$U(m, \lambda) = \sum_{n \ge 1} Q_n(\lambda)\, u^m_n$, where the series defining
$U(m, \lambda)$ converges absolutely.

Source's version: the proof of Proposition 1 derives the identity for $\Pi(m, \lambda)$, and
the equality of the seller's payoffs follows from it.

Source: derived here, for Proposition 1 of J. Eeckhout and P. Kircher, "Sorting versus
screening: Search frictions and competing mechanisms", *Journal of Economic Theory* 145(4) (2010),
1354–1385, read as posted by CREI: Section 2.2, and its proof, which is stated there for a ratio
$\lambda$ feasible for a given market utility. -/
theorem sellerPayoff_eq_of_isFullTrade {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∀ m : Mechanism, m.IsFullTrade →
      Summable (fun n : ℕ => M.Q (n + 1) ℓ * m.buyer (n + 1)) →
        M.sellerPayoff m ℓ = 1 - M.P 0 ℓ - ℓ * M.buyerPayoff m ℓ) ∧
    ∀ m m' : Mechanism, m.IsFullTrade → m'.IsFullTrade →
      Summable (fun n : ℕ => M.Q (n + 1) ℓ * m.buyer (n + 1)) →
      Summable (fun n : ℕ => M.Q (n + 1) ℓ * m'.buyer (n + 1)) →
      M.buyerPayoff m' ℓ = M.buyerPayoff m ℓ → M.sellerPayoff m' ℓ = M.sellerPayoff m ℓ := by
  have key : ∀ m : Mechanism, m.IsFullTrade →
      Summable (fun n : ℕ => M.Q (n + 1) ℓ * m.buyer (n + 1)) →
        M.sellerPayoff m ℓ = 1 - M.P 0 ℓ - ℓ * M.buyerPayoff m ℓ := by
    intro m hm hU
    -- the probabilities of meeting at least one buyer sum to `1 - P_0(λ)`
    have hP : HasSum (fun n : ℕ => M.P (n + 1) ℓ) (1 - M.P 0 ℓ) := by
      have h := (hasSum_nat_add_iff' 1).mpr (M.hasSum_P ℓ hℓ)
      rwa [sum_range_one] at h
    have hsum : HasSum (fun n : ℕ => M.P (n + 1) ℓ - ℓ * (M.Q (n + 1) ℓ * m.buyer (n + 1)))
        (1 - M.P 0 ℓ - ℓ * M.buyerPayoff m ℓ) :=
      hP.sub (hU.hasSum.mul_left ℓ)
    refine (hsum.congr_fun fun n => ?_).tsum_eq
    -- full trade and the consistency condition: `P_n π_n = P_n - n P_n u_n = P_n - λ Q_n u_n`
    have hft := hm (n + 1) (Nat.le_add_left 1 n)
    have hcons := M.consistency ℓ hℓ (n + 1) (Nat.le_add_left 1 n)
    have hseller : m.seller (n + 1) = 1 - ((n + 1 : ℕ) : ℝ) * m.buyer (n + 1) := by linarith
    rw [hseller]
    linear_combination (-m.buyer (n + 1)) * hcons
  refine ⟨key, fun m m' hm hm' hU hU' heq => ?_⟩
  rw [key m' hm' hU', key m hm hU, heq]

end MeetingTechnology

end MathlibExt.Economics.MechanismEquivalence
