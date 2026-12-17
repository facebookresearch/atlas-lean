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

set_option autoImplicit false

namespace WantedExt.Economics.OverlappingGenerationsOptimalityWanted

-- Partial derivative of u in its first argument.
private noncomputable def partialFst (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  deriv (fun a' => u a' b) a

-- Partial derivative of u in its second argument.
private noncomputable def partialSnd (u : ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  deriv (fun b' => u a b') b

-- Stationary feasibility, initial old included.
private def StationaryFeasible (n e₁ e₂ c₁ c₂ : ℝ) : Prop :=
  0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ / (1 + n) ≤ e₁ + e₂ / (1 + n)

-- u is strictly increasing in each argument on the nonnegative quadrant.
private def StrictlyIncreasingOnOrthant (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ a a' b, 0 ≤ a → a < a' → 0 ≤ b → u a b < u a' b) ∧
  ∀ a b b', 0 ≤ a → 0 ≤ b → b < b' → u a b < u a b'

-- Strict quasi-concavity of u on the nonnegative quadrant.
private def StrictlyQuasiconcaveOnOrthant (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ × ℝ, 0 ≤ a → 0 ≤ b → a ≠ b → ∀ θ : ℝ, 0 < θ → θ < 1 →
    min (u a.1 a.2) (u b.1 b.2) < u (θ * a.1 + (1 - θ) * b.1) (θ * a.2 + (1 - θ) * b.2)

-- Cohort size, with generation 0 the initial old.
private noncomputable def cohortSize (N₁ n : ℝ) (t : ℕ) : ℝ :=
  N₁ / (1 + n) * (1 + n) ^ t

-- Monetary equilibrium with money stock M, at every date from 1 on.
private def IsMonetaryEquilibrium (u : ℝ → ℝ → ℝ) (e₁ e₂ M : ℝ) (N P m : ℕ → ℝ) : Prop :=
  ∀ t, 1 ≤ t → 0 < P t ∧ 0 ≤ m t ∧ m t ≤ e₁ ∧
    (∀ m', 0 ≤ m' → m' ≤ e₁ →
      u (e₁ - m') (e₂ + m' * (P t / P (t + 1))) ≤
        u (e₁ - m t) (e₂ + m t * (P t / P (t + 1)))) ∧
    N t * m t * P t = M

-- Golden-rule price level.
private noncomputable def goldenPriceLevel (M N₁ n e₁ c₁ : ℝ) (t : ℕ) : ℝ :=
  M / (cohortSize N₁ n t * (e₁ - c₁))

/-- **Samuelson's biological interest rate theorem, as a statement to prove.** Let $n > -1$,
$e_1 > 0$ and $e_2 > 0$. Let $u(c_1, c_2)$ be continuous on the closed quadrant $[0, \infty)^2$ and
continuously differentiable on $(0, \infty)^2$, with partial derivatives $u_1 > 0$ and $u_2 > 0$ on
$(0, \infty)^2$, strictly increasing in each argument on $[0, \infty)^2$, and strictly quasi-concave
on $[0, \infty)^2$: for distinct points $a, b$ of $[0, \infty)^2$ and $0 < \theta < 1$,
$\min(u(a), u(b)) < u(\theta a + (1 - \theta) b)$. A pair $(c_1, c_2)$ is stationary feasible if
$c_1, c_2 \ge 0$ and $c_1 + c_2/(1 + n) \le e_1 + e_2/(1 + n)$.

(1) A stationary feasible pair $(c_1, c_2)$ with $c_1, c_2 > 0$ maximizes $u$ among
stationary feasible pairs if and only if $c_1 + c_2/(1 + n) = e_1 + e_2/(1 + n)$ and
$u_1(c_1, c_2)/u_2(c_1, c_2) = 1 + n$.

(2) Suppose $u_1(e_1, e_2)/u_2(e_1, e_2) < 1 + n$, and let $(c_1^*, c_2^*)$ with
$c_1^*, c_2^* > 0$ be stationary feasible and maximize $u$ among stationary feasible pairs.
Let $M > 0$ and $N_1 > 0$, and for $t \ge 0$ let $N_t = (N_1/(1 + n))(1 + n)^t$ and
$P_t = M/(N_t (e_1 - c_1^*))$. Then the price levels $P_t$ with real balances
$m_t = e_1 - c_1^*$ form a monetary equilibrium: for every $t \ge 1$, $P_t > 0$,
$0 \le m_t \le e_1$, $m_t$ maximizes $u(e_1 - m, e_2 + m P_t/P_{t+1})$ over
$m \in [0, e_1]$, and $N_t m_t P_t = M$. Moreover, for every $t \ge 1$,
$P_t/P_{t+1} = 1 + n$ and $e_2 + (e_1 - c_1^*) P_t/P_{t+1} = c_2^*$; the
$N_1/(1 + n)$ initial old, sharing $M$, consume $e_2 + M/((N_1/(1 + n)) P_1) = c_2^*$; and
$e_2 < c_2^*$ and $u(e_1, e_2) < u(c_1^*, c_2^*)$.

Source: P. A. Samuelson, *An Exact Consumption-Loan Model of Interest with or without the
Social Contrivance of Money*, Journal of Political Economy 66(6) (1958), 467–482,
https://doi.org/10.1086/258100; the section "Optimum property of the biological interest
rate", equations (10)–(13), pp. 472–473, for part (1), and the section "Conclusion: money
as a social contrivance", pp. 481–482, for part (2). -/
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

-- A feasible path from k₀.
private def IsFeasiblePath (f : ℝ → ℝ) (k₀ : ℝ) (k c : ℕ → ℝ) : Prop :=
  k 0 = k₀ ∧ ∀ t, 0 ≤ k t ∧ 0 ≤ c t ∧ k (t + 1) = f (k t) - c t

-- An inefficient feasible path: another feasible path weakly dominates its consumption,
-- strictly at some date.
private def IsInefficientPath (f : ℝ → ℝ) (k₀ : ℝ) (k c : ℕ → ℝ) : Prop :=
  IsFeasiblePath f k₀ k c ∧ ∃ k' c' : ℕ → ℝ, IsFeasiblePath f k₀ k' c' ∧
    (∀ t, c t ≤ c' t) ∧ ∃ t, c t < c' t

-- Support prices of a path.
private noncomputable def supportPrice (f : ℝ → ℝ) (k : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 / ∏ s ∈ Finset.range t, deriv f (k (s + 1))

/-- **Cass's criterion for dynamic efficiency, as a statement to prove.** Cass (1972, Section IV,
Theorem 3; not read; unverified) states that a feasible path of the aggregative neoclassical growth
model whose capital stock stays bounded and bounded away from zero is efficient exactly when the sum
of the reciprocals of its support prices diverges. The statement to prove here: let $f$ be twice
continuously differentiable on $[0, \infty)$, with $f(0) = 0$, and $f'(x) > 0$ and $f''(x) < 0$ for
every $x > 0$. A feasible path from $k_0$ is a pair of sequences $(k_t, c_t)_{t \ge 0}$ whose first
capital stock is $k_0$, with $k_t \ge 0$, $c_t \ge 0$ and $k_{t+1} = f(k_t) - c_t$ for every $t$; it
is inefficient if some feasible path $(k'_t, c'_t)$ from $k_0$ has $c'_t \ge c_t$ for every $t$,
with strict inequality for some $t$, and efficient otherwise. Let $(k_t, c_t)$ be a feasible path
from $k_0$ and let $\underline k > 0$ and $\bar k$ be such that $\underline k \le k_t \le \bar k$
for every $t$. Then:
(1) the path is inefficient if and only if $\sum_{t \ge 0} \prod_{s=1}^{t} f'(k_s)$
converges;
(2) with the support prices $p_t = 1/\prod_{s=1}^{t} f'(k_s)$, the path is efficient if and
only if $\sum_{t \ge 0} 1/p_t$ diverges;
(3) if $k_g > 0$ satisfies $f'(k_g) = 1$, and $\varepsilon > 0$ is such that
$k_t \ge k_g + \varepsilon$ for all large $t$, then the path is inefficient.

Source: D. Cass, *On capital overaccumulation in the aggregative, neoclassical model of
economic growth: A complete characterization*, Journal of Economic Theory 4(2) (1972),
200–223, https://doi.org/10.1016/0022-0531(72)90149-4; Section IV, Theorem 3 (not read;
unverified). -/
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
