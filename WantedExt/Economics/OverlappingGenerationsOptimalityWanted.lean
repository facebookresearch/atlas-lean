/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Wanted: overlapping generations and dynamic efficiency

Samuelson's biological interest rate theorem and Cass's criterion for dynamic efficiency.
-/

@[expose] public section

namespace WantedExt.Economics.OverlappingGenerationsOptimalityWanted

/-- Partial derivative in the first argument, `∂u/∂c₁`
(Samuelson 1958, https://doi.org/10.1086/258100). -/
noncomputable def partialFst (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  deriv (fun a' => u a' b) a

/-- Partial derivative in the second argument, `∂u/∂c₂`
(Samuelson 1958, https://doi.org/10.1086/258100). -/
noncomputable def partialSnd (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  deriv (fun b' => u a b') b

/-- Stationary feasibility, initial old included: `c₁, c₂ ≥ 0` and
`c₁ + c₂ / (1 + n) ≤ e₁ + e₂ / (1 + n)` (Samuelson 1958, https://doi.org/10.1086/258100). -/
def StationaryFeasible (n e₁ e₂ c₁ c₂ : ℝ) : Prop :=
  0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ / (1 + n) ≤ e₁ + e₂ / (1 + n)

/-- `u` is strictly increasing in each argument on the nonnegative quadrant
(Samuelson 1958, https://doi.org/10.1086/258100). -/
def StrictlyIncreasingOnOrthant (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ a a' b, 0 ≤ a → a < a' → 0 ≤ b → u a b < u a' b) ∧
  ∀ a b b', 0 ≤ a → 0 ≤ b → b < b' → u a b < u a b'

/-- Strict quasi-concavity of `u` on the nonnegative quadrant: for distinct points and
`0 < θ < 1`, `min (u a) (u b) < u (θ a + (1 - θ) b)`
(Samuelson 1958, https://doi.org/10.1086/258100). -/
def StrictlyQuasiconcaveOnOrthant (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ × ℝ, 0 ≤ a → 0 ≤ b → a ≠ b → ∀ θ : ℝ, 0 < θ → θ < 1 →
    min (u a.1 a.2) (u b.1 b.2) < u (θ * a.1 + (1 - θ) * b.1) (θ * a.2 + (1 - θ) * b.2)

/-- Cohort size `N_t = (N₁ / (1 + n)) (1 + n)^t`, so `N_0 = N₁ / (1 + n)`
(Samuelson 1958, https://doi.org/10.1086/258100). -/
noncomputable def cohortSize (N₁ n : ℝ) (t : ℕ) : ℝ :=
  N₁ / (1 + n) * (1 + n) ^ t

/-- Monetary equilibrium with money stock `M`: at every date `t ≥ 1`, `P_t > 0`, the
young's real balances `m_t ∈ [0, e₁]` maximize `u(e₁ - m, e₂ + m P_t / P_{t+1})`, and
`N_t m_t P_t = M` (Samuelson 1958, https://doi.org/10.1086/258100). -/
def IsMonetaryEquilibrium (u : ℝ → ℝ → ℝ) (e₁ e₂ M : ℝ) (N P m : ℕ → ℝ) : Prop :=
  ∀ t, 1 ≤ t → 0 < P t ∧ 0 ≤ m t ∧ m t ≤ e₁ ∧
    (∀ m', 0 ≤ m' → m' ≤ e₁ →
      u (e₁ - m') (e₂ + m' * (P t / P (t + 1))) ≤
        u (e₁ - m t) (e₂ + m t * (P t / P (t + 1)))) ∧
    N t * m t * P t = M

/-- Golden-rule price level `P_t = M / (N_t (e₁ - c₁*))`
(Samuelson 1958, https://doi.org/10.1086/258100). -/
noncomputable def goldenPriceLevel (M N₁ n e₁ c₁ : ℝ) (t : ℕ) : ℝ :=
  M / (cohortSize N₁ n t * (e₁ - c₁))

/-- **Samuelson's biological interest rate theorem.** With `e₁, e₂ > 0`, `u` continuously
differentiable with `u₁, u₂ > 0`, strictly increasing and strictly quasi-concave:
(1) a stationary feasible `c* ≫ 0` maximizes `u` among stationary feasible allocations
iff feasibility binds and `u₁/u₂ = 1 + n`; (2) if `u₁(e)/u₂(e) < 1 + n` and the golden rule
`c*` exists, the prices `P_t = M / (N_t (e₁ - c₁*))` form a monetary equilibrium with
return `1 + n`, every generation consumes `c*`, the initial old consume `c₂*`, and the
initial old and every later generation are strictly better off than in autarky.

Source: P. A. Samuelson, Journal of Political Economy 66(6) (1958), 467–482,
https://doi.org/10.1086/258100. -/
public theorem_wanted samuelson_biological_interest_rate
    (n e₁ e₂ : ℝ) (hn : -1 < n) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (u : ℝ → ℝ → ℝ)
    (hu : ContDiffOn ℝ 1 (fun v : ℝ × ℝ => u v.1 v.2) (Set.Ioi 0 ×ˢ Set.Ioi 0))
    (hucont : ContinuousOn (fun v : ℝ × ℝ => u v.1 v.2) (Set.Ici 0 ×ˢ Set.Ici 0))
    (hu₁ : ∀ a b, 0 < a → 0 < b → 0 < partialFst u a b)
    (hu₂ : ∀ a b, 0 < a → 0 < b → 0 < partialSnd u a b)
    (hmono : StrictlyIncreasingOnOrthant u) (hqc : StrictlyQuasiconcaveOnOrthant u) :
    (∀ c₁ c₂, 0 < c₁ → 0 < c₂ → StationaryFeasible n e₁ e₂ c₁ c₂ →
      ((∀ d₁ d₂, StationaryFeasible n e₁ e₂ d₁ d₂ → u d₁ d₂ ≤ u c₁ c₂) ↔
        c₁ + c₂ / (1 + n) = e₁ + e₂ / (1 + n) ∧
          partialFst u c₁ c₂ / partialSnd u c₁ c₂ = 1 + n)) ∧
    ∀ M N₁ c₁ c₂ : ℝ, 0 < M → 0 < N₁ →
      partialFst u e₁ e₂ / partialSnd u e₁ e₂ < 1 + n →
      0 < c₁ → 0 < c₂ → StationaryFeasible n e₁ e₂ c₁ c₂ →
      (∀ d₁ d₂, StationaryFeasible n e₁ e₂ d₁ d₂ → u d₁ d₂ ≤ u c₁ c₂) →
      IsMonetaryEquilibrium u e₁ e₂ M (cohortSize N₁ n) (goldenPriceLevel M N₁ n e₁ c₁)
        (fun _ => e₁ - c₁) ∧
      (∀ t, 1 ≤ t → goldenPriceLevel M N₁ n e₁ c₁ t /
        goldenPriceLevel M N₁ n e₁ c₁ (t + 1) = 1 + n) ∧
      (∀ t, 1 ≤ t → e₂ + (e₁ - c₁) * (goldenPriceLevel M N₁ n e₁ c₁ t /
        goldenPriceLevel M N₁ n e₁ c₁ (t + 1)) = c₂) ∧
      e₂ + M / (N₁ / (1 + n) * goldenPriceLevel M N₁ n e₁ c₁ 1) = c₂ ∧
      e₂ < c₂ ∧ u e₁ e₂ < u c₁ c₂

/-- A feasible path from `k₀`: `k₀ = k 0`, `k_t, c_t ≥ 0` and `k_{t+1} = f(k_t) - c_t`
(Cass 1972, https://doi.org/10.1016/0022-0531(72)90149-4). -/
def IsFeasiblePath (f : ℝ → ℝ) (k₀ : ℝ) (k c : ℕ → ℝ) : Prop :=
  k 0 = k₀ ∧ ∀ t, 0 ≤ k t ∧ 0 ≤ c t ∧ k (t + 1) = f (k t) - c t

/-- A feasible path is inefficient when another feasible path from `k₀` has `c'_t ≥ c_t`
for all `t`, strictly for some `t` (Cass 1972,
https://doi.org/10.1016/0022-0531(72)90149-4). -/
def IsInefficientPath (f : ℝ → ℝ) (k₀ : ℝ) (k c : ℕ → ℝ) : Prop :=
  IsFeasiblePath f k₀ k c ∧ ∃ k' c' : ℕ → ℝ, IsFeasiblePath f k₀ k' c' ∧
    (∀ t, c t ≤ c' t) ∧ ∃ t, c t < c' t

/-- Support prices `p_t = 1 / ∏_{s=1}^t f'(k_s)` of a path
(Cass 1972, https://doi.org/10.1016/0022-0531(72)90149-4). -/
noncomputable def supportPrice (f : ℝ → ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 / ∏ s ∈ Finset.range t, deriv f (k (s + 1))

/-- **Cass's criterion for dynamic efficiency.** With `f` twice continuously
differentiable, `f(0) = 0`, `f' > 0`, `f'' < 0`, a feasible path whose capital stays in
`[k̲, k̄] ⊂ (0, ∞)` is inefficient iff `∑_t ∏_{s=1}^t f'(k_s) < ∞`;
equivalently the path is efficient iff `∑_t 1 / p_t = ∞`; in particular, if
`f'(k_g) = 1` and eventually `k_t ≥ k_g + ε` with `ε > 0`, the path is inefficient.

Source: D. Cass, Journal of Economic Theory 4(2) (1972), 200–223,
https://doi.org/10.1016/0022-0531(72)90149-4. -/
public theorem_wanted cass_criterion_dynamic_efficiency
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 2 f (Set.Ici 0)) (hf₀ : f 0 = 0)
    (hf₁ : ∀ x, 0 < x → 0 < deriv f x) (hf₂ : ∀ x, 0 < x → deriv (deriv f) x < 0)
    (k₀ klo khi : ℝ) (hklo : 0 < klo) (k c : ℕ → ℝ)
    (hpath : IsFeasiblePath f k₀ k c) (hbdd : ∀ t, klo ≤ k t ∧ k t ≤ khi) :
    (IsInefficientPath f k₀ k c ↔
      Summable (fun t => ∏ s ∈ Finset.range t, deriv f (k (s + 1)))) ∧
    (¬ IsInefficientPath f k₀ k c ↔ ¬ Summable (fun t => 1 / supportPrice f k t)) ∧
    ∀ kg ε : ℝ, 0 < kg → deriv f kg = 1 → 0 < ε →
      (∃ T, ∀ t, T ≤ t → kg + ε ≤ k t) → IsInefficientPath f k₀ k c

end WantedExt.Economics.OverlappingGenerationsOptimalityWanted
