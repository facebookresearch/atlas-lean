/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProductMeasure

/-!
# Strategic oligopoly and search frictions

This module fixes the capacity-then-price duopoly, the repeated quantity oligopoly with
unobserved demand shocks and the sequential consumer search model, and states the
Kreps–Scheinkman theorem, the Green–Porter theorem and Diamond's paradox.
-/

set_option autoImplicit false

namespace WantedExt.Economics.StrategicOligopolySearchWanted

open MeasureTheory

/-! ### Capacity-then-price duopoly -/

-- Demand from inverse demand. $D$ is the demand of the inverse demand $P$ with choke quantity
-- $X_0$: on $(0, P(0))$ it inverts $P$ with values in $(0, X_0)$, $D(p) = 0$ for $p \ge P(0)$,
-- and by convention $D(p) = X_0$ for $p \le 0$ (a firm pricing at zero earns zero whatever it
-- sells).
private def IsDemandFor (P : ℝ → ℝ) (X₀ : ℝ) (D : ℝ → ℝ) : Prop :=
  (∀ p : ℝ, p ≤ 0 → D p = X₀) ∧
    (∀ p : ℝ, 0 < p → p < P 0 → 0 < D p ∧ D p < X₀ ∧ P (D p) = p) ∧
    ∀ p : ℝ, P 0 ≤ p → D p = 0

-- Sales under efficient rationing. Firm $i$ with capacity $\bar x_i$ and price $p_i$, facing a
-- rival with capacity $\bar x_j$ and price $p_j$, sells $\min\{\bar x_i, D(p_i)\}$ if $p_i <
-- p_j$, $\min\{\bar x_i, \max\{0, D(p_i) - \bar x_j\}\}$ if $p_i > p_j$, and $\min\{\bar x_i,
-- \max\{D(p)/2, D(p) - \bar x_j\}\}$ if $p_i = p_j = p$.
private noncomputable def capacitySales (D : ℝ → ℝ) (xi xj pi pj : ℝ) : ℝ :=
  if pi < pj then min xi (D pi)
  else if pj < pi then min xi (max 0 (D pi - xj))
  else min xi (max (D pi / 2) (D pi - xj))

-- Expected stage-2 revenue. Firm $i$'s expected revenue $\int\int p_i \cdot \mathrm{sales}_i(p_i,
-- p_j)\, d\sigma_j(p_j)\, d\sigma_i(p_i)$ when the firms draw prices independently from the mixed
-- strategies $\sigma_i$, $\sigma_j$.
private noncomputable def expectedRevenue (D : ℝ → ℝ) (xi xj : ℝ)
    (σi σj : ProbabilityMeasure ℝ) : ℝ :=
  ∫ p, ∫ q, p * capacitySales D xi xj p q ∂(σj : Measure ℝ) ∂(σi : Measure ℝ)

-- Expected revenue of a pure price. Firm $i$'s expected revenue from the price $p$ against the
-- rival's mixed strategy $\sigma_j$.
private noncomputable def pureRevenue (D : ℝ → ℝ) (xi xj p : ℝ) (σj : ProbabilityMeasure ℝ) : ℝ :=
  ∫ q, p * capacitySales D xi xj p q ∂(σj : Measure ℝ)

-- Price-subgame equilibrium. After capacities $(\bar x_1, \bar x_2)$, the mixed price strategies
-- $\sigma_1, \sigma_2$ (probability measures on prices $p \ge 0$) form a Nash equilibrium: no
-- price $p \ge 0$ gives either firm a higher expected revenue.
private def IsPriceEquilibrium (D : ℝ → ℝ) (x₁ x₂ : ℝ) (σ₁ σ₂ : ProbabilityMeasure ℝ) : Prop :=
  (σ₁ : Measure ℝ) (Set.Iio 0) = 0 ∧ (σ₂ : Measure ℝ) (Set.Iio 0) = 0 ∧
    (∀ p : ℝ, 0 ≤ p → pureRevenue D x₁ x₂ p σ₂ ≤ expectedRevenue D x₁ x₂ σ₁ σ₂) ∧
    ∀ p : ℝ, 0 ≤ p → pureRevenue D x₂ x₁ p σ₁ ≤ expectedRevenue D x₂ x₁ σ₂ σ₁

-- Subgame-perfect equilibrium of the capacity-then-price game. Capacities $(\bar x_1, \bar x_2)
-- \ge 0$ chosen in stage 1 and a stage-2 strategy $\sigma$ assigning mixed price strategies to
-- every capacity pair, such that $\sigma$ is a price equilibrium in every subgame and no firm
-- gains by deviating to another capacity $z \ge 0$, given stage-2 play $\sigma$ and capacity cost
-- $b$.
private def IsCapacityPriceSPE (D b : ℝ → ℝ) (x₁ x₂ : ℝ)
    (σ : ℝ → ℝ → ProbabilityMeasure ℝ × ProbabilityMeasure ℝ) : Prop :=
  0 ≤ x₁ ∧ 0 ≤ x₂ ∧
    (∀ z₁ z₂ : ℝ, 0 ≤ z₁ → 0 ≤ z₂ → IsPriceEquilibrium D z₁ z₂ (σ z₁ z₂).1 (σ z₁ z₂).2) ∧
    (∀ z : ℝ, 0 ≤ z → expectedRevenue D z x₂ (σ z x₂).1 (σ z x₂).2 - b z ≤
      expectedRevenue D x₁ x₂ (σ x₁ x₂).1 (σ x₁ x₂).2 - b x₁) ∧
    ∀ z : ℝ, 0 ≤ z → expectedRevenue D z x₁ (σ x₁ z).2 (σ x₁ z).1 - b z ≤
      expectedRevenue D x₂ x₁ (σ x₁ x₂).2 (σ x₁ x₂).1 - b x₂

-- Cournot equilibrium with cost $b$. A pair $(x^C_1, x^C_2) \ge 0$ with $x^C_i \in \arg\max_{x
-- \ge 0} (x P(x + x^C_j) - b(x))$ for $i \ne j$.
private def IsCournotEquilibrium (P b : ℝ → ℝ) (x₁ x₂ : ℝ) : Prop :=
  0 ≤ x₁ ∧ 0 ≤ x₂ ∧ (∀ x : ℝ, 0 ≤ x → x * P (x + x₂) - b x ≤ x₁ * P (x₁ + x₂) - b x₁) ∧
    ∀ x : ℝ, 0 ≤ x → x * P (x₁ + x) - b x ≤ x₂ * P (x₁ + x₂) - b x₂

/-- **Kreps–Scheinkman theorem: capacity precommitment and Bertrand competition yield Cournot.**

Two firms first choose capacities $\bar x_1, \bar x_2 \ge 0$ and then prices. Inverse demand
$P : \mathbb{R} \to \mathbb{R}$ has a choke quantity $X_0 > 0$: $P(X) \ge 0$ for all $X \ge 0$;
on $[0, X_0)$ it is strictly decreasing, concave, and twice differentiable ($P$ and its
derivative $P'$ are differentiable at every point of $[0, X_0)$); and $P(X) = 0$ for
$X \ge X_0$. The demand $D : \mathbb{R} \to \mathbb{R}$ satisfies $D(p) = X_0$ for $p \le 0$;
for $0 < p < P(0)$ it satisfies $0 < D(p) < X_0$ and $P(D(p)) = p$; and $D(p) = 0$ for
$p \ge P(0)$. The capacity cost $b : \mathbb{R} \to \mathbb{R}$ satisfies $b(0) = 0$, is convex
and nondecreasing on $[0, \infty)$, is twice differentiable at every $x \ge 0$ ($b$ and $b'$ are
differentiable there), and $0 < b'(0) < P(0)$. Production up to capacity is costless.

Under efficient rationing, a firm with capacity $\bar x_i$ charging $p_i$ against a rival with
capacity $\bar x_j$ charging $p_j$ sells $s_i(p_i, p_j) = \min \{ \bar x_i, D(p_i) \}$ if
$p_i < p_j$, $\min \{ \bar x_i, \max \{ 0, D(p_i) - \bar x_j \} \}$ if $p_i > p_j$, and
$\min \{ \bar x_i, \max \{ D(p_i)/2, D(p_i) - \bar x_j \} \}$ if $p_i = p_j$. When the firms draw
prices independently from probability measures $\sigma_i, \sigma_j$ on $\mathbb{R}$, firm $i$'s
expected revenue is $R_i(\sigma_i, \sigma_j) = \int \int p \, s_i(p, q) \, d\sigma_j(q) \,
d\sigma_i(p)$, and its expected revenue from a fixed price $p$ is
$\int p \, s_i(p, q) \, d\sigma_j(q)$. After capacities $(\bar x_1, \bar x_2)$, a pair of
probability measures $(\sigma_1, \sigma_2)$ is a price equilibrium when both give zero mass to
negative prices and, for each firm, no price $p \ge 0$ yields an expected revenue above its
expected revenue $R_i(\sigma_i, \sigma_j)$. A subgame-perfect equilibrium is a capacity pair
$(\bar x_1, \bar x_2)$ with $\bar x_1, \bar x_2 \ge 0$ together with a map $\sigma$ assigning to
every capacity pair $(z_1, z_2)$ a pair of probability measures $\sigma(z_1, z_2)$, such that
$\sigma(z_1, z_2)$ is a price equilibrium after every capacity pair with $z_1, z_2 \ge 0$, and no
firm $i$ can raise its expected revenue minus $b$ of its capacity by switching to another
capacity $z \ge 0$, given the price play $\sigma$ in the resulting subgame. A Cournot
equilibrium with cost $b$ is a pair $(x^C_1, x^C_2)$ with $x^C_1, x^C_2 \ge 0$ such that for
each firm $i$ and its rival $j$, $x P(x + x^C_j) - b(x) \le x^C_i P(x^C_1 + x^C_2) - b(x^C_i)$
for every $x \ge 0$.

Then there is exactly one Cournot equilibrium with cost $b$, and in every subgame-perfect
equilibrium with capacities $(\bar x_1, \bar x_2)$ and price play $\sigma$: the capacities
$(\bar x_1, \bar x_2)$ form the Cournot equilibrium with cost $b$; both measures of
$\sigma(\bar x_1, \bar x_2)$ are the unit point mass at the price
$P^* = P(\bar x_1 + \bar x_2)$; each firm $i$ sells its whole capacity, $s_i(P^*, P^*) =
\bar x_i$; and each firm earns its Cournot profit, its expected revenue minus $b(\bar x_i)$
being $\bar x_i P^* - b(\bar x_i)$.

Sources: Xavier Y. Wauthy, "From Bertrand to Cournot via Kreps and Scheinkman: a hazardous
journey", CEREC Working Paper 2014/3, 2014,
https://cerec.be/wp-content/uploads/2017/12/cahier2014_3.pdf, Section 4.1
(Bertrand-Edgeworth competition) (not read; unverified), crediting David M. Kreps and José A.
Scheinkman, "Quantity Precommitment and Bertrand Competition Yield Cournot Outcomes", The Bell
Journal of Economics 14(2), 1983, https://doi.org/10.2307/3003636 (not read; unverified). -/
public theorem_wanted krepsScheinkman (P b D : ℝ → ℝ) (X₀ : ℝ) (hX₀ : 0 < X₀)
    (hP_nonneg : ∀ X : ℝ, 0 ≤ X → 0 ≤ P X) (hP_anti : StrictAntiOn P (Set.Ico 0 X₀))
    (hP_concave : ConcaveOn ℝ (Set.Ico 0 X₀) P)
    (hP_diff : ∀ X ∈ Set.Ico 0 X₀, DifferentiableAt ℝ P X ∧ DifferentiableAt ℝ (deriv P) X)
    (hP_zero : ∀ X : ℝ, X₀ ≤ X → P X = 0) (hD : IsDemandFor P X₀ D)
    (hb0 : b 0 = 0) (hb_convex : ConvexOn ℝ (Set.Ici 0) b) (hb_mono : MonotoneOn b (Set.Ici 0))
    (hb_diff : ∀ x : ℝ, 0 ≤ x → DifferentiableAt ℝ b x ∧ DifferentiableAt ℝ (deriv b) x)
    (hb' : 0 < deriv b 0) (hb'P : deriv b 0 < P 0) :
    (∃! x : ℝ × ℝ, IsCournotEquilibrium P b x.1 x.2) ∧
      ∀ (x₁ x₂ : ℝ) (σ : ℝ → ℝ → ProbabilityMeasure ℝ × ProbabilityMeasure ℝ),
        IsCapacityPriceSPE D b x₁ x₂ σ →
          IsCournotEquilibrium P b x₁ x₂ ∧
          ((σ x₁ x₂).1 : Measure ℝ) = Measure.dirac (P (x₁ + x₂)) ∧
          ((σ x₁ x₂).2 : Measure ℝ) = Measure.dirac (P (x₁ + x₂)) ∧
          capacitySales D x₁ x₂ (P (x₁ + x₂)) (P (x₁ + x₂)) = x₁ ∧
          capacitySales D x₂ x₁ (P (x₁ + x₂)) (P (x₁ + x₂)) = x₂ ∧
          expectedRevenue D x₁ x₂ (σ x₁ x₂).1 (σ x₁ x₂).2 - b x₁ = x₁ * P (x₁ + x₂) - b x₁ ∧
          expectedRevenue D x₂ x₁ (σ x₁ x₂).2 (σ x₁ x₂).1 - b x₂ = x₂ * P (x₁ + x₂) - b x₂

/-! ### Repeated quantity oligopoly with unobserved demand shocks -/

-- Expected stage profit. $\pi_i(q) = q_i P(Q) - c_i(q_i)$ with $Q = \sum_j q_j$.
private def stageProfit {n : ℕ} (P : ℝ → ℝ) (c : Fin n → ℝ → ℝ) (q : Fin n → ℝ) (i : Fin n) : ℝ :=
  q i * P (∑ j, q j) - c i (q i)

-- Reversion probability. For the shock law $\mu$, $\Phi(Q) = \mu\{\theta : \theta P(Q) < \bar
-- p\}$, the probability that a normal period with total output $Q$ has realized price $\theta
-- P(Q)$ below the trigger price $\bar p$.
private noncomputable def reversionProb (μ : ProbabilityMeasure ℝ) (P : ℝ → ℝ) (pbar Q : ℝ) : ℝ :=
  ((μ : Measure ℝ) {θ : ℝ | θ * P Q < pbar}).toReal

-- Trigger outputs. In phase $k$, firm $j$ produces its collusive output $q^*_j$ when $k = 0$ (a
-- normal period) and its static Cournot output $q^c_j$ when $k > 0$ (a reversionary period).
private def triggerOutput {n : ℕ} (qstar qc : Fin n → ℝ) (k : ℕ) (j : Fin n) : ℝ :=
  if k = 0 then qstar j else qc j

-- Phase transition of the trigger strategy. Phase $k$ counts the reversionary periods left, phase
-- $0$ being normal. After a normal period with realized price $p < \bar p$ the next $T - 1$
-- periods are reversionary; after a normal period with $p \ge \bar p$ play stays normal; a
-- reversionary phase $k > 0$ moves to $k - 1$.
private noncomputable def nextPhase (pbar : ℝ) (T k : ℕ) (p : ℝ) : ℕ :=
  if k = 0 then (if p < pbar then T - 1 else 0) else k - 1

-- Phase after a public price history. The phase reached from a normal start after the realized
-- prices $h$, listed in chronological order.
private noncomputable def phaseAfter (pbar : ℝ) (T : ℕ) (h : List ℝ) : ℕ :=
  h.foldl (nextPhase pbar T) 0

-- Output profile against a deviation. After the public price history $h$, every firm $j \ne i$
-- follows the trigger strategy and firm $i$ produces $\sigma(h)$.
private noncomputable def deviationProfile {n : ℕ} (pbar : ℝ) (T : ℕ) (qstar qc : Fin n → ℝ)
    (i : Fin n) (σ : List ℝ → ℝ) (h : List ℝ) : Fin n → ℝ :=
  Function.update (triggerOutput qstar qc (phaseAfter pbar T h)) i (σ h)

-- Finite-horizon expected discounted payoff. Firm $i$'s expected payoff over the next $N$ periods
-- after the price history $h$ when it uses the strategy $\sigma$ and the others follow the
-- trigger strategy: the current expected stage profit plus $\beta$ times the expectation, over
-- the i.i.d. shock $\theta \sim \mu$, of the payoff after appending the realized price $\theta
-- P(Q)$.
private noncomputable def horizonValue {n : ℕ} (μ : ProbabilityMeasure ℝ) (P : ℝ → ℝ)
    (c : Fin n → ℝ → ℝ) (β pbar : ℝ) (T : ℕ) (qstar qc : Fin n → ℝ) (i : Fin n)
    (σ : List ℝ → ℝ) : ℕ → List ℝ → ℝ
  | 0, _ => 0
  | N + 1, h => stageProfit P c (deviationProfile pbar T qstar qc i σ h) i +
      β * ∫ θ, horizonValue μ P c β pbar T qstar qc i σ N
        (h ++ [θ * P (∑ j, deviationProfile pbar T qstar qc i σ h j)]) ∂(μ : Measure ℝ)

-- Expected discounted payoff. The limit of the finite-horizon payoffs as $N \to \infty$, firm
-- $i$'s expected discounted payoff from the history $h$ on.
private noncomputable def continuationValue {n : ℕ} (μ : ProbabilityMeasure ℝ) (P : ℝ → ℝ)
    (c : Fin n → ℝ → ℝ) (β pbar : ℝ) (T : ℕ) (qstar qc : Fin n → ℝ) (i : Fin n)
    (σ : List ℝ → ℝ) (h : List ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun N => horizonValue μ P c β pbar T qstar qc i σ N h

-- Stationary strategy. Produce $x$ in every normal period and the static Cournot output $q^c_i$
-- in every reversionary period; with $x = q^*_i$ this is firm $i$'s trigger strategy.
private noncomputable def stationaryStrategy {n : ℕ} (pbar : ℝ) (T : ℕ) (qc : Fin n → ℝ) (i : Fin n)
    (x : ℝ) (h : List ℝ) : ℝ :=
  if phaseAfter pbar T h = 0 then x else qc i

-- Admissible strategy. A pure strategy of a firm maps public price histories (its own past
-- outputs being determined by them) to outputs in $[0, \bar q]$, measurably for each history
-- length.
private def IsAdmissibleStrategy (qbar : ℝ) (σ : List ℝ → ℝ) : Prop :=
  (∀ h : List ℝ, σ h ∈ Set.Icc 0 qbar) ∧
    ∀ k : ℕ, Measurable fun x : Fin k → ℝ => σ (List.ofFn x)

-- Perfect trigger equilibrium. At every public history, no firm gains in expected discounted
-- payoff by switching from its trigger strategy to any admissible strategy while the others
-- follow the trigger strategy.
private def IsPerfectTriggerEquilibrium {n : ℕ} (μ : ProbabilityMeasure ℝ) (P : ℝ → ℝ)
    (c : Fin n → ℝ → ℝ) (β pbar qbar : ℝ) (T : ℕ) (qstar qc : Fin n → ℝ) : Prop :=
  ∀ (i : Fin n) (σ : List ℝ → ℝ), IsAdmissibleStrategy qbar σ → ∀ h : List ℝ,
    continuationValue μ P c β pbar T qstar qc i σ h ≤
      continuationValue μ P c β pbar T qstar qc i (stationaryStrategy pbar T qc i (qstar i)) h

-- Closed-form normal-period value. $V_i(x) = \frac{\pi_i + \Phi(Q) \frac{\beta - \beta^T}{1 -
-- \beta} \pi^c_i} {1 - \beta + (\beta - \beta^T) \Phi(Q)}$, where $\pi_i$ and $Q$ are computed at
-- $q^*$ with $q^*_i$ replaced by $x$ and $\pi^c_i$ is the static Cournot profit.
private noncomputable def normalValue {n : ℕ} (μ : ProbabilityMeasure ℝ) (P : ℝ → ℝ)
    (c : Fin n → ℝ → ℝ) (β pbar : ℝ) (T : ℕ) (qstar qc : Fin n → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  (stageProfit P c (Function.update qstar i x) i +
      reversionProb μ P pbar (∑ j, Function.update qstar i x j) * ((β - β ^ T) / (1 - β)) *
        stageProfit P c qc i) /
    (1 - β + (β - β ^ T) * reversionProb μ P pbar (∑ j, Function.update qstar i x j))

-- Phase path under the trigger profile. For a shock sequence $\omega$, the phase at date $t$ when
-- every firm follows the trigger strategy.
private noncomputable def triggerPhase {n : ℕ} (P : ℝ → ℝ) (pbar : ℝ) (T : ℕ) (qstar qc : Fin n → ℝ)
    (ω : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => nextPhase pbar T (triggerPhase P pbar T qstar qc ω t)
      (ω t * P (∑ j, triggerOutput qstar qc (triggerPhase P pbar T qstar qc ω t) j))

/-- **Green–Porter collusion under imperfect monitoring.**

In the repeated oligopoly, $n \ge 2$ firms $i \in \{1, \dots, n\}$ choose outputs in
$[0, \bar q]$ with $\bar q > 0$ in periods $t = 0, 1, 2, \dots$; with total output $Q$ the
realized price is $\theta P(Q)$, where the demand shocks $\theta$ are independent draws from a
probability measure $\mu$ on $\mathbb{R}$. Inverse demand $P : \mathbb{R} \to \mathbb{R}$
satisfies, at every $Q \in [0, n \bar q]$, $P(Q) > 0$, $P$ is differentiable at $Q$ with
$P'(Q) < 0$, and $P'$ is continuous on $[0, n \bar q]$. The shocks are nonnegative,
$\mu((-\infty, 0)) = 0$, and the distribution function $F(x) = \mu((-\infty, x])$ has, at every
$x > 0$, derivative $f(x) > 0$, where $f : \mathbb{R} \to \mathbb{R}$ is continuous on
$(0, \infty)$. Firm $i$ has a cost function $c_i : \mathbb{R} \to \mathbb{R}$ that is
differentiable with continuous derivative, and its stage profit at the output profile $q$ is
$\pi_i(q) = q_i P(\sum_j q_j) - c_i(q_i)$. The discount factor satisfies $0 < \beta < 1$. The
profile $q^c$ is a static Cournot equilibrium: $q^c_i \in [0, \bar q]$ and
$\pi_i(q^c \text{ with } q^c_i \text{ replaced by } x) \le \pi_i(q^c)$ for every firm $i$ and
every $x \in [0, \bar q]$; write $\pi^c_i = \pi_i(q^c)$. Fix collusive outputs
$q^* = (q^*_1, \dots, q^*_n)$, a trigger price $\bar p > 0$ and a punishment length $T \ge 2$.

The trigger strategy profile labels each period by a phase $k \in \mathbb{N}$, the number of
reversionary periods left, with phase $0$ normal and play starting in phase $0$. In phase $0$
firm $j$ produces $q^*_j$ and in phase $k > 0$ it produces $q^c_j$. From phase $0$ with realized
price $p$, the next phase is $T - 1$ if $p < \bar p$ and $0$ otherwise; from phase $k > 0$ the
next phase is $k - 1$. The phase after a public price history is obtained by applying this rule
to the prices in chronological order from phase $0$. A strategy of firm $i$ maps each finite
price history to an output; it is admissible when its outputs lie in $[0, \bar q]$ and it is
measurable in the prices for each history length. When firm $i$ uses the strategy $s$ and the
other firms follow the trigger profile, firm $i$'s $N$-period value after the history $h$ is
$0$ for $N = 0$, and for $N + 1$ is its stage profit at the current output profile plus $\beta$
times the expectation over $\theta \sim \mu$ of its $N$-period value after appending the realized
price $\theta P(Q)$ to $h$, where $Q$ is current total output; its expected discounted payoff
$W_i(s, h)$ is the limit of these values as $N \to \infty$. For $x \in [0, \bar q]$, the
stationary strategy $s_x$ produces $x$ in every normal period and $q^c_i$ in every reversionary
period, so $s_{q^*_i}$ is firm $i$'s trigger strategy. The trigger profile is a perfect
equilibrium when, for every firm $i$, every admissible strategy $s$ and every history $h$,
$W_i(s, h) \le W_i(s_{q^*_i}, h)$. The reversion probability at total output $Q$ is
$\Phi(Q) = \mu(\{ \theta : \theta P(Q) < \bar p \})$. Writing $q^{(i, x)}$ for $q^*$ with
$q^*_i$ replaced by $x$ and $Q^{(i, x)} = \sum_j q^{(i, x)}_j$, the normal-period value is
$$V_i(x) = \frac{\pi_i(q^{(i, x)}) + \Phi(Q^{(i, x)}) \frac{\beta - \beta^T}{1 - \beta}
\pi^c_i}{1 - \beta + (\beta - \beta^T) \Phi(Q^{(i, x)})}.$$
Write $Q^* = \sum_j q^*_j$.

Then:

1. for every firm $i$ and $x \in [0, \bar q]$, the expected discounted payoff of $s_x$ from the
   empty history equals $V_i(x)$;
2. if $q^*_i \in [0, \bar q]$ for every $i$, the trigger profile is a perfect equilibrium if
   and only if $V_i(x) \le V_i(q^*_i)$ for every firm $i$ and every $x \in [0, \bar q]$;
3. if $q^*_i \in (0, \bar q)$ for every $i$, each $V_i$ is concave on $[0, \bar q]$, and for
   every firm $i$
   $\big( 1 - \beta + (\beta - \beta^T) \Phi(Q^*) \big) \frac{d}{dx} \pi_i(q^{(i, x)})
   \big|_{x = q^*_i} = (\beta - \beta^T) \Phi'(Q^*) \big( \pi_i(q^*) - \pi^c_i \big)$, then the
   trigger profile is a perfect equilibrium;
4. if $q^*_i \in [0, \bar q]$ for every $i$, then $0 < \Phi(Q^*) < 1$, and, for almost every
   shock sequence $\omega = (\omega_0, \omega_1, \dots)$ under the product measure of copies of
   $\mu$, the phase path of the trigger profile (phase $0$ at date $0$, and the phase at date
   $t + 1$ obtained from the phase at date $t$ and the realized price $\omega_t P(Q_t)$, with
   $Q_t$ the total trigger output in that phase) has infinitely many dates $t$ at which the
   phase is $0$ and the phase at $t + 1$ is not $0$, so reversionary episodes start infinitely
   often although no firm deviates.

Source: Edward J. Green and Robert H. Porter, "Noncooperative Collusion under Imperfect Price
Information", Econometrica 52(1), 1984, https://doi.org/10.2307/1911462, Section 2: the value of
a normal period (equation (3)), the equilibrium condition (equation (4)), and the first-order
condition (equations (5)–(6)) (not read; unverified). -/
public theorem_wanted greenPorter {n : ℕ} (hn : 2 ≤ n) (μ : ProbabilityMeasure ℝ)
    (P dens : ℝ → ℝ) (c : Fin n → ℝ → ℝ) (β : ℝ) (T : ℕ) (pbar qbar : ℝ)
    (qstar qc : Fin n → ℝ) (hqbar : 0 < qbar) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 2 ≤ T)
    (hpbar : 0 < pbar)
    (hP : ∀ Q ∈ Set.Icc 0 (n * qbar), 0 < P Q ∧ HasDerivAt P (deriv P Q) Q ∧ deriv P Q < 0)
    (hP' : ContinuousOn (deriv P) (Set.Icc 0 (n * qbar)))
    (hμ_nonneg : (μ : Measure ℝ) (Set.Iio 0) = 0)
    (hμ_dens : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => ((μ : Measure ℝ) (Set.Iic y)).toReal) (dens x) x ∧ 0 < dens x)
    (hdens : ContinuousOn dens (Set.Ioi 0))
    (hc : ∀ i : Fin n, Differentiable ℝ (c i) ∧ Continuous (deriv (c i)))
    (hqc : ∀ i : Fin n, qc i ∈ Set.Icc 0 qbar ∧ ∀ x ∈ Set.Icc 0 qbar,
      stageProfit P c (Function.update qc i x) i ≤ stageProfit P c qc i) :
    (∀ (i : Fin n) (x : ℝ), x ∈ Set.Icc 0 qbar →
      continuationValue μ P c β pbar T qstar qc i (stationaryStrategy pbar T qc i x) [] =
        normalValue μ P c β pbar T qstar qc i x) ∧
      ((∀ i : Fin n, qstar i ∈ Set.Icc 0 qbar) →
        (IsPerfectTriggerEquilibrium μ P c β pbar qbar T qstar qc ↔
          ∀ i : Fin n, ∀ x ∈ Set.Icc 0 qbar, normalValue μ P c β pbar T qstar qc i x ≤
            normalValue μ P c β pbar T qstar qc i (qstar i))) ∧
      ((∀ i : Fin n, qstar i ∈ Set.Ioo 0 qbar) →
        (∀ i : Fin n,
          ConcaveOn ℝ (Set.Icc 0 qbar) (normalValue μ P c β pbar T qstar qc i)) →
        (∀ i : Fin n,
          (1 - β + (β - β ^ T) * reversionProb μ P pbar (∑ j, qstar j)) *
              deriv (fun x => stageProfit P c (Function.update qstar i x) i) (qstar i) =
            (β - β ^ T) * deriv (reversionProb μ P pbar) (∑ j, qstar j) *
              (stageProfit P c qstar i - stageProfit P c qc i)) →
        IsPerfectTriggerEquilibrium μ P c β pbar qbar T qstar qc) ∧
      ((∀ i : Fin n, qstar i ∈ Set.Icc 0 qbar) →
        0 < reversionProb μ P pbar (∑ j, qstar j) ∧
          reversionProb μ P pbar (∑ j, qstar j) < 1 ∧
          ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => (μ : Measure ℝ)),
            {t : ℕ | triggerPhase P pbar T qstar qc ω t = 0 ∧
              triggerPhase P pbar T qstar qc ω (t + 1) ≠ 0}.Infinite)

/-! ### Sequential consumer search -/

-- Belief update after a quote. Consumers know the equilibrium prices as a multiset but not which
-- firm charges which. Their beliefs are the list $R$ of equilibrium prices not yet accounted for;
-- the remaining unvisited firms' quotes are believed to be draws without replacement from $R$.
-- After observing a quote $x$ that occurs in $R$, one copy of $x$ is removed; after an off-path
-- quote $x \notin R$, $R$ is kept (passive beliefs: the unvisited firms' quotes are then believed
-- to be the first draws without replacement from $R$). The update uses only the observed quote.
private noncomputable def updateBeliefs (R : List ℝ) (x : ℝ) : List ℝ :=
  if x ∈ R then R.erase x else R

-- Optimal search value. With $r$ unvisited firms, belief list $R$ and best recalled offer $b$,
-- the optimal value is the larger of the stopping value $\max\{v - b, 0\}$ and, if $r > 0$, the
-- value of paying $s$ for one more quote drawn uniformly without replacement from $R$, $-s +
-- \frac{1}{|R|} \sum_{i} W(r - 1, R \setminus R_i, \min\{b, R_i\})$.
private noncomputable def searchValue (s v : ℝ) : ℕ → List ℝ → ℝ → ℝ
  | 0, _, b => max (v - b) 0
  | r + 1, R, b =>
    max (max (v - b) 0)
      (-s + (∑ i : Fin R.length, searchValue s v r (R.eraseIdx i) (min b R[i])) /
        (R.length : ℝ))

-- Value of continuing to search. With $r \ge 1$ unvisited firms, belief list $R$ and best
-- recalled offer $b$, the expected value of paying $s$ for one more quote and then searching
-- optimally, $-s + \frac{1}{|R|} \sum_{i} W(r - 1, R \setminus R_i, \min\{b, R_i\})$.
private noncomputable def continueValue (s v : ℝ) (r : ℕ) (R : List ℝ) (b : ℝ) : ℝ :=
  -s + (∑ i : Fin R.length, searchValue s v (r - 1) (R.eraseIdx i) (min b R[i])) /
    (R.length : ℝ)

-- Purchase share at stopping. A consumer who stops with visited set $V$ and best recalled offer
-- $b$ buys if $b \le v$, from a visited firm charging $b$, splitting equally among such firms;
-- this is the share bought from firm $k$.
private noncomputable def buyShare {n : ℕ} (q : Fin n → ℝ) (v : ℝ) (k : Fin n) (V : Finset (Fin n))
    (b : ℝ) : ℝ :=
  if b ≤ v ∧ k ∈ V ∧ q k = b then 1 / ((V.filter fun j => q j = b).card : ℝ) else 0

-- Purchase probability from firm $k$ under optimal sequential search. At actual prices $q$, a
-- consumer with visited set $V$, best recalled offer $b$ and belief list $R$ decides from
-- observables only: the number of unvisited firms, $b$ and $R$, which depends only on the quotes
-- seen (so a firm's deviation does not change what consumers expect of the other firms). The
-- consumer stops when no firm is unvisited or stopping is at least as good as continuing (ties
-- broken toward stopping); otherwise the next firm is a uniformly random unvisited firm $j$, and
-- the beliefs are updated with its quote $q_j$.
private noncomputable def purchaseShare {n : ℕ} (q : Fin n → ℝ) (s v : ℝ) (k : Fin n) :
    ℕ → Finset (Fin n) → ℝ → List ℝ → ℝ
  | 0, V, b, _ => buyShare q v k V b
  | m + 1, V, b, R =>
    if Finset.univ \ V = ∅ ∨
        continueValue s v (Finset.univ \ V).card R b ≤ max (v - b) 0 then
      buyShare q v k V b
    else
      (∑ j ∈ Finset.univ \ V,
          purchaseShare q s v k m (insert j V) (min b (q j)) (updateBeliefs R (q j))) /
        ((Finset.univ \ V).card : ℝ)

-- Sales of firm $k$. A unit mass of consumers each sample one of the $n$ firms uniformly at
-- random for free, start from the beliefs $p_1, \dots, p_n$ updated with that first quote, and
-- then search optimally with recall: $\mathrm{sales}_k = \frac{1}{n} \sum_j \Pr(\text{buy from }
-- k \mid \text{first sample } j)$.
private noncomputable def searchSales {n : ℕ} (p q : Fin n → ℝ) (s v : ℝ) (k : Fin n) : ℝ :=
  (∑ j, purchaseShare q s v k n {j} (q j) (updateBeliefs (List.ofFn p) (q j))) / (n : ℝ)

-- Search equilibrium. A price vector $p$ is an equilibrium with unit cost $c$ when no firm $k$
-- raises its profit $(x - c) \cdot \mathrm{sales}_k$ by charging any other price $x$, given
-- optimal consumer search under the equilibrium beliefs $p$.
private noncomputable def IsSearchEquilibrium {n : ℕ} (p : Fin n → ℝ) (s v c : ℝ) : Prop :=
  ∀ (k : Fin n) (x : ℝ),
    (x - c) * searchSales p (Function.update p k x) s v k ≤ (p k - c) * searchSales p p s v k

/-- **Diamond's paradox in sequential consumer search.**

There are $n \ge 1$ firms $k \in \{1, \dots, n\}$ selling a homogeneous good at unit cost $c$
to a unit mass of consumers who each value one unit at $v > c$; each further price quote costs
$s > 0$. Consumers know the equilibrium price vector $p = (p_1, \dots, p_n)$ only as a list of
prices; their beliefs are the list $B$ of equilibrium prices not yet accounted for. After
observing a quote $x$ that occurs in $B$ they remove one copy of $x$ from $B$, and after a quote
not in $B$ they keep $B$. With $m$ unvisited firms, beliefs $B$ and best recalled offer $b$, the
optimal search value $W(m, B, b)$ is $\max \{ v - b, 0 \}$ when $m = 0$, and for $m \ge 1$ is
the larger of $\max \{ v - b, 0 \}$ and
$-s + \frac{1}{|B|} \sum_{\ell} W(m - 1, B \setminus B_\ell, \min \{ b, B_\ell \})$, the sum
running over the positions $\ell$ of the list $B$ and $B \setminus B_\ell$ being $B$ with its
$\ell$-th entry removed; the value of continuing is the second expression. At actual prices
$q = (q_1, \dots, q_n)$, a consumer who stops with visited set $S$ and best recalled offer $b$
buys from firm $k$ with probability $1 / |\{ j \in S : q_j = b \}|$ if $b \le v$, $k \in S$ and
$q_k = b$, and with probability $0$ otherwise. The probability $\Pi_k(d, S, b, B)$ of buying
from firm $k$ with at most $d$ further steps is this stopping share when $d = 0$; for $d \ge 1$
it is the stopping share if every firm is visited or the value of continuing with $|N \setminus
S|$ unvisited firms is at most $\max \{ v - b, 0 \}$ (ties broken toward stopping), and
otherwise it is the average over the unvisited firms $j$ of
$\Pi_k(d - 1, S \cup \{ j \}, \min \{ b, q_j \}, B')$, where $B'$ is $B$ updated with the quote
$q_j$. Firm $k$'s sales at actual prices $q$ when consumers hold the equilibrium beliefs $p$ are
$\mathrm{sales}_k(p, q) = \frac{1}{n} \sum_j \Pi_k(n, \{ j \}, q_j, B_j)$, where $B_j$ is the
list $p_1, \dots, p_n$ updated with the free first quote $q_j$. The price vector $p$ is an
equilibrium when, for every firm $k$ and every price $x$, $(x - c) \, \mathrm{sales}_k(p, q) \le
(p_k - c) \, \mathrm{sales}_k(p, p)$, where $q$ is $p$ with $p_k$ replaced by $x$.

Then $p$ is an equilibrium if and only if $p_1 = \dots = p_n = v$. Moreover, if
$p_1 = \dots = p_n = v$, then a consumer whose free first quote comes from firm $j$ buys from
firm $j$ with probability one and from every other firm with probability zero (that is,
$\Pi_k(n, \{ j \}, p_j, B_j)$ is $1$ for $k = j$ and $0$ for $k \ne j$), and consumer surplus
$\sum_k \mathrm{sales}_k(p, p) (v - p_k)$ is zero.

Sources: Paul Belleflamme and Martin Peitz, Industrial Organization: Markets and Strategies,
Cambridge University Press, 2010, Section 7.1.2 (consumer search; the Diamond paradox)
(not read; unverified), crediting Peter A. Diamond, "A model of price adjustment", Journal of
Economic Theory 3(2), 1971, https://doi.org/10.1016/0022-0531(71)90013-5
(not read; unverified). -/
public theorem_wanted diamond_paradox {n : ℕ} (hn : 1 ≤ n) (c v s : ℝ)
    (hcv : c < v) (hs : 0 < s) (p : Fin n → ℝ) :
    (IsSearchEquilibrium p s v c ↔ ∀ k : Fin n, p k = v) ∧
      ((∀ k : Fin n, p k = v) →
        (∀ j k : Fin n, purchaseShare p s v k n {j} (p j) (updateBeliefs (List.ofFn p) (p j)) =
          if k = j then 1 else 0) ∧
        ∑ k, searchSales p p s v k * (v - p k) = 0)

end WantedExt.Economics.StrategicOligopolySearchWanted
