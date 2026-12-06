/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Expected cost of institutional incentives in finite populations -/

@[expose] public section

namespace WantedExt.Biology.InstitutionalIncentiveCostWanted

open Filter Topology
open scoped ContDiff

/-- The cooperator-minus-defector payoff difference in the donation game. -/
noncomputable def donationPayoffDifference (N : ℕ) (b c : ℝ) : ℝ :=
  -(c + b / ((N : ℝ) - 1))

/-- The cooperator-minus-defector payoff difference in the public goods game. -/
noncomputable def publicGoodsPayoffDifference (N n : ℕ) (r c : ℝ) : ℝ :=
  -c * (1 - r * ((N : ℝ) - n) / ((n : ℝ) * ((N : ℝ) - 1)))

/-- A Fermi step from physical state `i.val + 1`; `up = true` adds a cooperator. -/
noncomputable def fermiStep (N : ℕ) (β δ θ : ℝ) (i : Fin (N - 1))
    (up : Bool) : ℝ :=
  let k : ℝ := (i.val : ℝ) + 1
  k * ((N : ℝ) - k) / (N : ℝ) ^ 2 /
    (1 + Real.exp ((if up then -β else β) * (δ + θ)))

/-- The transient Fermi matrix, including holding probabilities. Index `i` represents
`i.val + 1` cooperators; transitions to absorbing states `0` and `N` are omitted. -/
noncomputable def transientMatrix (N : ℕ) (β δ θ : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  fun i j =>
    if i = j then 1 - fermiStep N β δ θ i true - fermiStep N β δ θ i false
    else if j.val = i.val + 1 then fermiStep N β δ θ i true
    else if i.val = j.val + 1 then fermiStep N β δ θ i false
    else 0

/-- The fundamental matrix `(I - U)⁻¹` of the transient states. -/
noncomputable def fundamentalMatrix (N : ℕ) (β δ θ : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  (1 - transientMatrix N β δ θ)⁻¹

/-- Expected total incentive cost when the initial cooperator count is equally likely
to be `1` or `N - 1`. `reward = true` pays each cooperator, and `reward = false` pays for
punishing each defector. The value for `N < 2` is an auxiliary extension by zero. -/
noncomputable def expectedCost (reward : Bool) (N : ℕ) (β δ θ : ℝ) : ℝ :=
  if hN : 2 ≤ N then
    let first : Fin (N - 1) := ⟨0, by omega⟩
    let last : Fin (N - 1) := ⟨N - 2, by omega⟩
    let F := fundamentalMatrix N β δ θ
    θ * ∑ i : Fin (N - 1), (F first i + F last i) / 2 *
      (if reward then (i.val : ℝ) + 1 else (N : ℝ) - ((i.val : ℝ) + 1))
  else 0

/-- **Expected cost of institutional reward and punishment.** For either incentive,
the Fermi birth–death chain has constant payoff difference `δ < 0`, selection intensity
`β ≥ 0`, and population size `N ≥ 2`. Mutants arise equally from either absorbing state.
Writing `H_N = harmonic (N - 1)`, the expected cost is smooth on all real incentives,
lies between `N² θ (H_N + 1/(N-1))/2` and `N(N-1) θ (H_N+1)` for `θ ≥ 0`, has the
displayed donation and public-goods large-population limits for fixed `θ > 0`, and tends
to `N² θ H_N` as `β → 0`.

The nonnegative-incentive restriction preserves the cost inequalities; strict positivity
in the normalized limits excludes division by zero. The donation game assumes `b > c > 0`.
The public goods game assumes fixed group size `n ≥ 2`, `1 < r < n`, and `c > 0`;
its populations eventually satisfy `N ≥ n`. Smoothness refers to the real extension of
the cost, whereas the weak-selection limit uses physical incentives `θ ≥ 0`.

Source: Manh Hong Duong and The Anh Han, "Cost efficiency of institutional incentives in
finite populations", arXiv:2103.01131, Section 2 and Theorem 3.1(1)–(4),
https://doi.org/10.48550/arXiv.2103.01131. The public-goods limit uses
`1 + exp (-β |θ - c(1-r/n)|)`, following the limit of `exp (β(θ+δ))` in the proof of
Proposition 1.11. The printed expression in Theorem 3.1(3), equation (11),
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
