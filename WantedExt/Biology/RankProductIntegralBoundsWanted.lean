/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.UniformOn

@[expose] public section

namespace WantedExt.Biology.RankProductIntegralBoundsWanted

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable def rankProductCount (n k : ℕ) (ρ : ℝ) : ℕ :=
  ∑ r ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 n),
    if ((∏ i, r i : ℕ) : ℝ) ≤ ρ then 1 else 0

noncomputable def rankProductUpperBound (n : ℕ) : ℕ → ℝ → ℝ
  | 0, ρ => if 1 ≤ ρ then 1 else 0
  | k + 1, ρ =>
      if 1 ≤ ρ then
        rankProductUpperBound n k ρ +
          ∫ r in (1 : ℝ)..min ρ (n : ℝ), rankProductUpperBound n k (ρ / r)
      else 0

/-- Null distribution recursion and integral upper bound for the rank product.

Let `n ≥ 1` (`hn`). For a natural `k` and real `ρ`, `rankProductCount n k ρ` is `G_k(ρ)`:
the number of rank vectors in `{1, …, n}^k` whose product is at most `ρ`, as a sum over
`Fintype.piFinset` of the `Θ(ρ - prod)` indicators, unfolding to the page's nested sums.
`rankProductUpperBound n k ρ` is `Gbar_k(ρ)`: `Θ(ρ - 1)` at `k = 0`, `0` for `ρ < 1`, and
`Gbar_{k-1}(ρ) + ∫_1^min(ρ,n) Gbar_{k-1}(ρ/r) dr` for `ρ ≥ 1` at `k ≥ 1`, with the
oriented `intervalIntegral`.

Then: under the product of `k` uniform laws on `{1, …, n}` (the joint law of `k`
independent null ranks), the rank product is at most `ρ` with probability `G_k(ρ)/n^k`;
`G_0(ρ) = Θ(ρ - 1) = Gbar_0(ρ)`; `G_k(ρ) = 0` for `ρ < 1` and `n^k` for `ρ ≥ n^k`;
splitting off the first rank gives `G_{k+1}(ρ) = ∑_{r=1}^n G_k(ρ/r)` and the
`G_k(ρ) + ∑_{2 ≤ r ≤ min(ρ,n)} G_k(ρ/r)` form; and for every `k` and `ρ ≤ n^k`,
`G_k(ρ) ≤ Gbar_k(ρ)`. `hn` states the source's nonempty-rank-set convention.

Source: T. Heskes, R. Eisinga and R. Breitling, "A fast algorithm for determining bounds
and accurate approximate p-values of the rank product statistic for replicate
experiments", BMC Bioinformatics 15 (2014) 367, Methods, Eq (1), Theorem 1 with Eqs (2)
and (3) (proof in Additional file 1), and the constraint after Eq (4) and Eq (5),
https://doi.org/10.1186/s12859-014-0367-1, PMCID PMC4245829. Only the upper bound
(Eq (2)) is stated here. -/
public theorem_wanted rankProduct_null_recursion_integralBound
    (n : ℕ) (hn : 1 ≤ n) :
    (∀ (k : ℕ) (ρ : ℝ), Measure.pi (fun _ : Fin k => uniformOn (Set.Icc 1 n : Set ℕ))
        {r | ((∏ i, r i : ℕ) : ℝ) ≤ ρ} =
        (rankProductCount n k ρ : ℝ≥0∞) / (n : ℝ≥0∞) ^ k) ∧
    (∀ ρ : ℝ, (rankProductCount n 0 ρ : ℝ) = if 1 ≤ ρ then 1 else 0) ∧
    (∀ ρ : ℝ, rankProductUpperBound n 0 ρ = (rankProductCount n 0 ρ : ℝ)) ∧
    (∀ (k : ℕ) (ρ : ℝ), ρ < 1 → rankProductCount n k ρ = 0) ∧
    (∀ (k : ℕ) (ρ : ℝ), (n : ℝ) ^ k ≤ ρ → rankProductCount n k ρ = n ^ k) ∧
    (∀ (k : ℕ) (ρ : ℝ), rankProductCount n (k + 1) ρ =
        ∑ r ∈ Finset.Icc 1 n, rankProductCount n k (ρ / (r : ℝ))) ∧
    (∀ (k : ℕ) (ρ : ℝ), rankProductCount n (k + 1) ρ = rankProductCount n k ρ +
        ∑ r ∈ Finset.Icc 2 n with ((r : ℕ) : ℝ) ≤ ρ, rankProductCount n k (ρ / (r : ℝ))) ∧
    (∀ (k : ℕ) (ρ : ℝ), ρ ≤ (n : ℝ) ^ k →
        (rankProductCount n k ρ : ℝ) ≤ rankProductUpperBound n k ρ)

end WantedExt.Biology.RankProductIntegralBoundsWanted
