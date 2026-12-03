/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.LogisticDelayEpidemic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Positivity, boundedness and characteristic roots of the logistic delay epidemic equation

The equations, the characteristic function `h` and their elementary properties (the
equilibria, the scaling of Section 3, the deviation equation (5.1), the real and imaginary
parts (6.2)–(6.3) of `h(s) = 0`) are in `Domains.Biology.Epidemiology.LogisticDelayEpidemic`.
The statement below collects the results of N. Sauer, *Epidemics: towards understanding
undulation and decay*, Afrika Matematika 36 (2025), 100, doi:10.1007/s13370-025-01318-5: Section
3, Theorems 4.1, 4.2, 6.4 and 9.1 (with Lemma 6.1 and Propositions 6.2 and 6.3) and Corollary 8.3
of the journal version, which are Section 3, Theorems 4.1, 4.2, 6.1 and 9.1 (with Lemma 6.1 and
Propositions 6.1 and 6.2) and Corollary 8.1 of arXiv:2206.03133; the equation numbers cited here
are the same in both. From Section 6 on, the source makes the standing assumption (6.5)
`B = ρ b e^b > 1`; Corollary 8.3 (arXiv 8.1) and Theorem 9.1 are stated under it.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.LogisticDelayEpidemicWanted

open Domains.Biology.Epidemiology.LogisticDelayEpidemic
open Real Set Filter
open scoped Topology

-- The first two clauses of the root statement are `deriv_charFun_ne_zero` (as
-- `ρ b e^{b + 1} = B e > 1`) and `re_lt_of_charFun_eq_zero` in the proved module.
-- The source proves the upper bound of Theorem 4.2(a) from (4.5) as
-- `g > β* + (g₀ - β*) e^{-i(t)} > β* + (g₀ - β*) e^{-β̃ t}`, with `g = 1/f` and `g₀ = 1/f₀`;
-- the second step needs `g₀ ≥ β*`, that is `f₀ ≤ 1/β*`. The bound holds for every `f₀ > 0`:
-- with `G = β* + (g₀ - β*) e^{-β̃ t}` (the reciprocal of the logistic solution), (4.1) gives
-- `(e^{β̃ t} (g - G))' = β̃ γ* f(t - 1) g(t) e^{β̃ t} > 0` and `g(0) = G(0)`, so `f < 1/G`
-- for `t > 0`.
/-- **Positivity, boundedness and characteristic roots of the logistic delay epidemic
equation** (Sauer 2025; theorem numbers of the journal version, with those of arXiv:2206.03133
in brackets where they differ). Let `β, γ, τ > 0` be the infection rate, the recovery rate and
the infectious period, and let `β̃ = β τ`, `β* = β / (β + γ)`, `b = β̃ β*`, `ρ = γ / β`, `c = ρ b`
(which equals `β̃ γ / (β + γ)`), `B = ρ b e^b` and `k(x) = √(c² e^{-2x} - (x + b)²)`. Then:

1. (Section 3) If a solution `F` of `F'(t) = F(t) {β [1 - F(t)] - γ F(t - τ)}` (`IsSolution`,
   with any history) converges to a limit `L ≠ 0` as `t → ∞`, then `L = β / (β + γ)`.
2. (Theorems 4.1 and 4.2) Let `φ` be continuous and positive on `[-1, 0]` and `f₀ = φ(0)`. The
   scaled equation `f'(t) = β̃ f(t) {1 - β* f(t) - γ* f(t - 1)}`, `γ* = γ / (β + γ)`, has a
   solution with history `φ` (`IsScaledSolution`), and every such solution satisfies
   `0 < f(t) < f₀ / (β* f₀ + (1 - β* f₀) e^{-β̃ t})` for `t > 0`; hence `f(t) < max f₀ (1/β*)`
   for `t > 0` and, for every `δ > 0`, `f(t) < 1/β* + δ` for all large `t`; and if `f(t)`
   converges as `t → ∞`, its limit is `1`.
3. (Theorem 6.4 [6.1], with Lemma 6.1, Propositions 6.2 [6.1] and 6.3(c) [6.2(c)] and
   eq. (6.4)) Assume `B > 1`. All zeros of the characteristic function
   `h(s) = s + b (1 + ρ e^{-s})` (`charFun b ρ`) are simple (`h'(s) ≠ 0`), and all lie in a
   half-plane `Re s < p` for some `p > 0`. There is a unique real `x_M > -b` with
   `c e^{-x_M} = x_M + b`, and: `c² e^{-2x} - (x + b)² ≥ 0` for `x ≤ x_M`; for `x ≤ x_M`,
   `k(x) = 0` iff `x = x_M`; every zero `s` of `h` with `Im s ≠ 0` has `Re s ≤ x_M` and
   `|Im s| = k(Re s)`; there is a strictly decreasing sequence `x_n → -∞` with `x_n < x_M`,
   `k(x_n) > 0` and `h(x_n + i k(x_n)) = h(x_n - i k(x_n)) = 0`; and `x_M > 0` iff `ρ > 1`, which
   holds iff `γ > β`.
4. (Corollary 8.3 [8.1], under the standing assumption (6.5) `B > 1`) Assume `B > 1`, that
   every zero of `h` has negative real part, and `c < π`. There are `μ > 0` and `K` such that, for
   every `M`, every solution `ε` of `ε'(t) + b ε(t) + c ε(t - 1) = 0`
   (`IsLinearSolution b c 0`) whose history is continuous on `[-1, 0]` and bounded there in
   absolute value by `M` satisfies `|ε(t)| ≤ K M e^{-μ t}` for all `t ≥ 0`: the solutions decay
   to `0` exponentially, uniformly in the history.
5. (Theorem 9.1, under (6.5)) Under the hypotheses of 4, let `φ` be continuous and positive on
   `[-1, 0]`, `f` a solution of the scaled equation with history `φ`, and `ε₀` a solution of
   `ε'(t) + b ε(t) + c ε(t - 1) = 0` with history `φ - 1`. If
   `v(t) = -(f(t) - 1) [b (f(t) - 1) + c (f(t - 1) - 1)]` converges as `t → ∞`, then
   `f(t) - 1 - ε₀(t) → 0`. Here `f - 1` solves the linear equation forced by `v` with history
   `φ - 1` (`IsScaledSolution.isLinearSolution_deviation`), so `f - 1 - ε₀` is the response to
   `v` from the zero history. -/
theorem_wanted positivity_boundedness_and_characteristic_roots
    {β γ τ βt βs b ρ c : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hτ : 0 < τ)
    (hβt : βt = β * τ) (hβs : βs = β / (β + γ)) (hb : b = βt * βs) (hρ : ρ = γ / β)
    (hc : c = ρ * b) {k : ℝ → ℝ} (hk : ∀ x, k x = √(c ^ 2 * exp (-2 * x) - (x + b) ^ 2)) :
    (∀ (Φ F : ℝ → ℝ) (L : ℝ), IsSolution β γ τ Φ F → Tendsto F atTop (𝓝 L) → L ≠ 0 →
      L = β / (β + γ)) ∧
    (∀ φ : ℝ → ℝ, ContinuousOn φ (Icc (-1) 0) → (∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t) →
      (∃ f, IsScaledSolution β γ τ φ f) ∧
      ∀ f, IsScaledSolution β γ τ φ f →
        (∀ t, 0 < t →
          0 < f t ∧ f t < φ 0 / (βs * φ 0 + (1 - βs * φ 0) * exp (-(βt * t)))) ∧
        (∀ t, 0 < t → f t < max (φ 0) βs⁻¹) ∧
        (∀ δ, 0 < δ → ∀ᶠ t in atTop, f t < βs⁻¹ + δ) ∧
        ∀ L, Tendsto f atTop (𝓝 L) → L = 1) ∧
    (1 < ρ * b * exp b →
      (∀ s, charFun b ρ s = 0 → deriv (charFun b ρ) s ≠ 0) ∧
      (∃ p, 0 < p ∧ ∀ s, charFun b ρ s = 0 → s.re < p) ∧
      ∃ xM, -b < xM ∧ c * exp (-xM) = xM + b ∧
        (∀ x, -b < x → c * exp (-x) = x + b → x = xM) ∧
        (∀ x ≤ xM, 0 ≤ c ^ 2 * exp (-2 * x) - (x + b) ^ 2) ∧
        (∀ x ≤ xM, k x = 0 ↔ x = xM) ∧
        (∀ s, charFun b ρ s = 0 → s.im ≠ 0 → s.re ≤ xM ∧ |s.im| = k s.re) ∧
        (∃ x : ℕ → ℝ, StrictAnti x ∧ Tendsto x atTop atBot ∧
          ∀ n, x n < xM ∧ 0 < k (x n) ∧ charFun b ρ (x n + k (x n) * Complex.I) = 0 ∧
            charFun b ρ (x n - k (x n) * Complex.I) = 0) ∧
        (0 < xM ↔ 1 < ρ) ∧ (1 < ρ ↔ β < γ)) ∧
    (1 < ρ * b * exp b → (∀ s, charFun b ρ s = 0 → s.re < 0) → c < π →
      ∃ μ K : ℝ, 0 < μ ∧ ∀ (φ ε : ℝ → ℝ) (M : ℝ), ContinuousOn φ (Icc (-1) 0) →
        (∀ t ∈ Icc (-1 : ℝ) 0, |φ t| ≤ M) → IsLinearSolution b c 0 φ ε →
        ∀ t, 0 ≤ t → |ε t| ≤ K * M * exp (-(μ * t))) ∧
    (1 < ρ * b * exp b → (∀ s, charFun b ρ s = 0 → s.re < 0) → c < π →
      ∀ φ f ε₀ : ℝ → ℝ, ContinuousOn φ (Icc (-1) 0) → (∀ t ∈ Icc (-1 : ℝ) 0, 0 < φ t) →
        IsScaledSolution β γ τ φ f → IsLinearSolution b c 0 (fun t => φ t - 1) ε₀ →
        (∃ L, Tendsto (fun t => -(f t - 1) * (b * (f t - 1) + c * (f (t - 1) - 1))) atTop
          (𝓝 L)) →
        Tendsto (fun t => f t - 1 - ε₀ t) atTop (𝓝 0))

end WantedExt.Biology.Epidemiology.LogisticDelayEpidemicWanted
