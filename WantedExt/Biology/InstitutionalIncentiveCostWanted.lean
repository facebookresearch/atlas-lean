/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.InstitutionalIncentiveCost
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Expected cost of institutional incentives in finite populations -/

@[expose] public section

namespace WantedExt.Biology.InstitutionalIncentiveCostWanted

open Filter Topology
open scoped ContDiff
open Domains.Biology.Dynamics.InstitutionalIncentiveCost

/-- **Expected cost of institutional reward and punishment.** For either incentive,
the Fermi birth–death chain has constant payoff difference `δ < 0`, selection intensity
`β ≥ 0`, and population size `N ≥ 2`. Mutants arise equally from either absorbing state.
Writing `H_N = harmonic (N - 1)`, the expected cost is smooth on all real incentives,
lies between `N² θ (H_N + 1/(N-1))/2` and `N(N-1) θ (H_N+1)` for `θ ≥ 0`, and tends to
`N² θ H_N` as `β → 0` for `θ ≥ 0`. For fixed `θ > 0`, the cost divided by
`N² θ (ln N + γ)/2` tends to `1 + exp (-β |θ - c|)` in the donation game and to
`1 + exp (-β |θ - c(1-r/n)|)` in the public goods game as `N → ∞`.

The nonnegative-incentive restriction preserves the cost inequalities; strict positivity
in the normalized limits excludes division by zero. The donation game assumes `b > c > 0`.
The public goods game assumes fixed group size `n ≥ 2`, `1 < r < n`, and `c > 0`;
its populations eventually satisfy `N ≥ n`. Smoothness refers to the real extension of
the cost, whereas the weak-selection limit uses physical incentives `θ ≥ 0`.

Source: Manh Hong Duong and The Anh Han, "Cost efficiency of institutional incentives for
promoting cooperation in finite populations", Proc. R. Soc. A 477 (2021), 20210568,
https://doi.org/10.1098/rspa.2021.0568: §2(b) (the cost, and smoothness, shown in its
electronic supplementary material) and Theorem 3.1 (I)–(III), equations (3.2)–(3.4). The
public-goods limit uses `1 + exp (-β |θ - c(1-r/n)|)`, following the limit of
`exp (β(θ+δ))` in the proof of Proposition 1.11 of arXiv:2103.01131v1. The printed expression
in Theorem 3.1(II), equation (3.3) (Theorem 3.1(3), equation (11), in arXiv v1),
`1 + exp (-β |θ-c|) exp (βcr/n)`, agrees with it only when `θ ≤ c(1-r/n)`. -/
public theorem_wanted expectedCost_smooth_bounds_limits (reward : Bool) :
    (∀ (N : ℕ) (hN : 2 ≤ N) (β δ : ℝ) (hβ : 0 ≤ β) (hδ : δ < 0),
      ContDiff ℝ ∞ (expectedCost reward N β δ)) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N) (β δ θ : ℝ) (hβ : 0 ≤ β) (hδ : δ < 0)
      (hθ : 0 ≤ θ),
      (N : ℝ) ^ 2 * θ / 2 * ((harmonic (N - 1) : ℝ) + 1 / ((N : ℝ) - 1)) ≤
        expectedCost reward N β δ θ ∧
      expectedCost reward N β δ θ ≤
        (N : ℝ) * ((N : ℝ) - 1) * θ * ((harmonic (N - 1) : ℝ) + 1)) ∧
    ((∀ (b c β θ : ℝ) (hc : 0 < c) (hb : c < b) (hβ : 0 ≤ β) (hθ : 0 < θ),
      Tendsto (fun N : ℕ =>
        expectedCost reward N β (donationPayoffDifference N b c) θ /
          ((N : ℝ) ^ 2 * θ / 2 * (Real.log N + Real.eulerMascheroniConstant)))
        atTop (𝓝 (1 + Real.exp (-β * |θ - c|)))) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n) (r c β θ : ℝ) (hr₁ : 1 < r) (hr₂ : r < n)
      (hc : 0 < c) (hβ : 0 ≤ β) (hθ : 0 < θ),
      Tendsto (fun N : ℕ =>
        expectedCost reward N β (publicGoodsPayoffDifference N n r c) θ /
          ((N : ℝ) ^ 2 * θ / 2 * (Real.log N + Real.eulerMascheroniConstant)))
        atTop (𝓝 (1 + Real.exp (-β * |θ - c * (1 - r / n)|))))) ∧
    (∀ (N : ℕ) (hN : 2 ≤ N) (δ θ : ℝ) (hδ : δ < 0) (hθ : 0 ≤ θ),
      Tendsto (fun β : ℝ => expectedCost reward N β δ θ) (𝓝 0)
        (𝓝 ((N : ℝ) ^ 2 * θ * (harmonic (N - 1) : ℝ))))

end WantedExt.Biology.InstitutionalIncentiveCostWanted
