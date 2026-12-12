/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Tâtonnement and informational efficiency

Statements of Scarf's global instability example for Walrasian tâtonnement, Uzawa's
equivalence of Walras's existence theorem with Brouwer's fixed point theorem, the
Grossman–Stiglitz impossibility of informationally efficient markets, and the Milgrom–Stokey
no-trade theorem.
-/

@[expose] public section

namespace WantedExt.Economics.TatonnementInformationalEfficiencyWanted

open MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal NNReal

noncomputable section

/-- The open orthant $\mathbb{R}^3_{++}$. -/
def positiveOrthant3 : Set (Fin 3 → ℝ) := {p | ∀ i, 0 < p i}

/-- Scarf's aggregate excess demand, indices taken modulo $3$:
$Z_i(p) = p_i / (p_i + p_{i+1}) + p_{i-1} / (p_{i-1} + p_i) - 1$. -/
def scarfExcessDemand (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => p i / (p i + p (i + 1)) + p (i - 1) / (p (i - 1) + p i) - 1

/-- Consumer $i$'s Leontief utility $u_i(x) = \min(x_i, x_{i+1})$, indices modulo $3$. -/
def scarfUtility (i : Fin 3) (x : Fin 3 → ℝ) : ℝ := min (x i) (x (i + 1))

/-- Consumer $i$'s budget set at prices $p$, with endowment one unit of commodity $i$:
$\{x \in \mathbb{R}^3_+ \mid p \cdot x \le p_i\}$. -/
def scarfBudget (p : Fin 3 → ℝ) (i : Fin 3) : Set (Fin 3 → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∑ j, p j * x j ≤ p i}

/-- Consumer $i$'s demand at prices $p$: $p_i / (p_i + p_{i+1})$ units of each of commodities
$i$ and $i + 1$ and nothing of the third commodity. -/
def scarfDemand (p : Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  fun j => if j = i ∨ j = i + 1 then p i / (p i + p (i + 1)) else 0

/-- **Scarf's Global Instability of Walrasian Tâtonnement.** For three consumers with Leontief
utilities $u_i(x) = \min(x_i, x_{i+1})$ and endowment one unit of commodity $i$, each
consumer's demand is the unique maximizer of $u_i$ on the budget set, the excess demand $Z$ is
the sum of the demands minus the endowments, and $Z$ is smooth on $\mathbb{R}^3_{++}$,
homogeneous of degree zero and satisfies Walras's law;
$Z(p) = 0$ exactly when $p_1 = p_2 = p_3$; and from every $p(0) \in \mathbb{R}^3_{++}$ off
the equilibrium ray the tâtonnement $\dot{p} = Z(p)$ has a unique solution on $[0, \infty)$
that stays in $\mathbb{R}^3_{++}$, keeps $\lVert p \rVert^2$ and $p_1 p_2 p_3$ constant, stays at
squared Euclidean distance at least some $\delta > 0$ from the line $\mathbb{R} (1, 1, 1)$, and
does not converge to an equilibrium price.

Source: H. Scarf, "Some Examples of Global Instability of the Competitive Equilibrium",
Internat. Econom. Rev. 1 (1960) 157–172, https://doi.org/10.2307/2556215. -/
theorem_wanted scarf_global_instability_tatonnement :
    (∀ p ∈ positiveOrthant3, ∀ i, scarfDemand p i ∈ scarfBudget p i ∧
      ∀ x ∈ scarfBudget p i, scarfUtility i x ≤ scarfUtility i (scarfDemand p i) ∧
        (scarfUtility i (scarfDemand p i) ≤ scarfUtility i x → x = scarfDemand p i)) ∧
    (∀ p ∈ positiveOrthant3,
      scarfExcessDemand p = ∑ i, (scarfDemand p i - Pi.single i (1 : ℝ))) ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) scarfExcessDemand positiveOrthant3 ∧
    (∀ p ∈ positiveOrthant3, ∀ c : ℝ, 0 < c → scarfExcessDemand (c • p) = scarfExcessDemand p) ∧
    (∀ p ∈ positiveOrthant3, ∑ i, p i * scarfExcessDemand p i = 0) ∧
    (∀ p ∈ positiveOrthant3, scarfExcessDemand p = 0 ↔ p 0 = p 1 ∧ p 1 = p 2) ∧
    ∀ p₀ ∈ positiveOrthant3, ¬ (p₀ 0 = p₀ 1 ∧ p₀ 1 = p₀ 2) →
      ∃ γ : ℝ → Fin 3 → ℝ, γ 0 = p₀ ∧ (∀ t, 0 ≤ t → γ t ∈ positiveOrthant3) ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt γ (scarfExcessDemand (γ t)) (Set.Ici 0) t) ∧
        (∀ γ' : ℝ → Fin 3 → ℝ, γ' 0 = p₀ → (∀ t, 0 ≤ t → γ' t ∈ positiveOrthant3) →
          (∀ t, 0 ≤ t → HasDerivWithinAt γ' (scarfExcessDemand (γ' t)) (Set.Ici 0) t) →
          ∀ t, 0 ≤ t → γ' t = γ t) ∧
        (∀ t, 0 ≤ t → ∑ i, γ t i ^ 2 = ∑ i, p₀ i ^ 2) ∧
        (∀ t, 0 ≤ t → ∏ i, γ t i = ∏ i, p₀ i) ∧
        (∃ δ > (0 : ℝ), ∀ t, 0 ≤ t → ∀ c : ℝ, δ ≤ ∑ i, (γ t i - c) ^ 2) ∧
        ¬ ∃ q ∈ positiveOrthant3, scarfExcessDemand q = 0 ∧ Tendsto γ atTop (𝓝 q)

/-- The price simplex $\Delta = \{p \in \mathbb{R}^n_+ \mid \sum_i p_i = 1\}$. -/
def priceSimplex (n : ℕ) : Set (Fin n → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- $(\mathrm{W}_n)$: every continuous $Z \colon \Delta \to \mathbb{R}^n$ with Walras's law
$p \cdot Z(p) = 0$ has some $p^* \in \Delta$ with $Z(p^*) \le 0$. -/
def WalrasExistence (n : ℕ) : Prop :=
  ∀ Z : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn Z (priceSimplex n) →
    (∀ p ∈ priceSimplex n, ∑ i, p i * Z p i = 0) → ∃ p ∈ priceSimplex n, ∀ i, Z p i ≤ 0

/-- $(\mathrm{B}_n)$: every continuous $f \colon \Delta \to \Delta$ has a fixed point. -/
def BrouwerFixedPoint (n : ℕ) : Prop :=
  ∀ f : (Fin n → ℝ) → Fin n → ℝ, ContinuousOn f (priceSimplex n) →
    Set.MapsTo f (priceSimplex n) (priceSimplex n) → ∃ p ∈ priceSimplex n, f p = p

/-- **Uzawa's Equivalence of Walras's Existence Theorem and Brouwer's Fixed Point Theorem.**
For every $n \ge 1$, $(\mathrm{W}_n) \iff (\mathrm{B}_n)$; moreover, under Walras's law, a
$p^* \in \Delta$ with $Z(p^*) \le 0$ has $Z_i(p^*) = 0$ whenever $p^*_i > 0$.

Source: H. Uzawa, "Walras's Existence Theorem and Brouwer's Fixed-Point Theorem", Econom. Stud.
Quart. 13 (1962) 59–62; reprinted in Preference, Production, and Capital, Cambridge University
Press (1989) 175–178, https://doi.org/10.1017/cbo9780511664496.013. -/
theorem_wanted uzawa_walrasExistence_iff_brouwer (n : ℕ) (hn : 1 ≤ n) :
    (WalrasExistence n ↔ BrouwerFixedPoint n) ∧
      ∀ Z : (Fin n → ℝ) → Fin n → ℝ, (∀ p ∈ priceSimplex n, ∑ i, p i * Z p i = 0) →
        ∀ p ∈ priceSimplex n, (∀ i, Z p i ≤ 0) → ∀ i, 0 < p i → Z p i = 0

/-- $\int e^{-a W} \, dP \in [0, \infty]$; maximizing expected utility
$\mathbb{E}[-e^{-aW}]$ means minimizing this quantity. -/
def expLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (a : ℝ) (W : Ω → ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (Real.exp (-(a * W ω))) ∂P

/-- The loss $\int e^{-a W} \, dP$ of an informed trader using the demand rule $D(\theta, p)$
under the price rule $P(\theta, x)$, with final wealth
$W = W_0 + (\theta + \varepsilon - P) D - c$. -/
def gsInformedLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θ ε xs : Ω → ℝ)
    (a c W₀ : ℝ) (priceFn D : ℝ × ℝ → ℝ) : ℝ≥0∞ :=
  expLoss P a fun ω => W₀ + (θ ω + ε ω - priceFn (θ ω, xs ω)) *
    D (θ ω, priceFn (θ ω, xs ω)) - c

/-- The loss $\int e^{-a W} \, dP$ of an uninformed trader using the demand rule $D(p)$ under the
price rule $P(\theta, x)$, with final wealth $W = W_0 + (\theta + \varepsilon - P) D$. -/
def gsUninformedLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (θ ε xs : Ω → ℝ)
    (a W₀ : ℝ) (priceFn : ℝ × ℝ → ℝ) (D : ℝ → ℝ) : ℝ≥0∞ :=
  expLoss P a fun ω => W₀ + (θ ω + ε ω - priceFn (θ ω, xs ω)) * D (priceFn (θ ω, xs ω))

/-- The conditional loss $\int e^{-a (W_0 + (u - p) d)} \, d\nu(u)$ of holding $d$ units of the
risky asset bought at price $p$, when the payoff $u$ has conditional law $\nu$ given the trader's
information; minimizing it maximizes conditional expected CARA utility. -/
def gsCondLoss (ν : Measure ℝ) (a W₀ p d : ℝ) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (Real.exp (-(a * (W₀ + (u - p) * d)))) ∂ν

/-- A rational expectations equilibrium of the Grossman–Stiglitz market with a fraction
$\lambda$ of informed traders, stated with decision functions on the observation spaces: a
measurable price function $P(\theta, x)$, a measurable informed demand $D_I(\theta, p)$ and a
measurable uninformed demand $D_U(p)$ such that:

- the market clears for every $(\theta, x)$:
  $\lambda D_I(\theta, P(\theta, x)) + (1 - \lambda) D_U(P(\theta, x)) = x$;
- each demand minimizes the ex ante loss $\mathbb{E}[e^{-aW}]$ among measurable demand rules on
  the same observations;
- informed optimality holds at every observation: the conditional law of
  $u = \theta + \varepsilon$ given $(\theta, P)$ is $N(\theta, \sigma_\varepsilon^2)$, and for
  every $(\theta, p)$ the demand $D_I(\theta, p)$ minimizes the conditional loss under
  $N(\theta, \sigma_\varepsilon^2)$ with wealth $W_0 - c$;
- uninformed optimality holds at every price: the conditional law of $u$ given $P$ is a
  Gaussian $N(m(p), v)$ with an affine conditional mean $m(p) = c_0 + c_1 p$ (so $m$ is
  determined at every price, not only almost everywhere), and for every $p$ the demand
  $D_U(p)$ minimizes the conditional loss under $N(m(p), v)$. -/
def IsGSRationalExpectationsEquilibrium {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (θ ε xs : Ω → ℝ) (θbar : ℝ) (vε : ℝ≥0) (a c W₀ lam : ℝ)
    (priceFn demI : ℝ × ℝ → ℝ) (demU : ℝ → ℝ) : Prop :=
  Measurable priceFn ∧ Measurable demI ∧ Measurable demU ∧
    (∀ th x : ℝ, lam * demI (th, priceFn (th, x)) + (1 - lam) * demU (priceFn (th, x)) = x) ∧
    (∀ D : ℝ × ℝ → ℝ, Measurable D →
      gsInformedLoss P θ ε xs a c W₀ priceFn demI ≤ gsInformedLoss P θ ε xs a c W₀ priceFn D) ∧
    (∀ D : ℝ → ℝ, Measurable D →
      gsUninformedLoss P θ ε xs a W₀ priceFn demU ≤ gsUninformedLoss P θ ε xs a W₀ priceFn D) ∧
    (∀ᵐ q ∂(P.map fun ω => (θ ω, priceFn (θ ω, xs ω))),
      condDistrib (fun ω => θ ω + ε ω) (fun ω => (θ ω, priceFn (θ ω, xs ω))) P q =
        gaussianReal q.1 vε) ∧
    (∀ th p d : ℝ, gsCondLoss (gaussianReal th vε) a (W₀ - c) p (demI (th, p)) ≤
      gsCondLoss (gaussianReal th vε) a (W₀ - c) p d) ∧
    ∃ (mU : ℝ → ℝ) (vU : ℝ≥0), (∃ c₀ c₁ : ℝ, ∀ p, mU p = c₀ + c₁ * p) ∧
      (lam = 0 → ∀ p, mU p = θbar) ∧
      (∀ᵐ p ∂(P.map fun ω => priceFn (θ ω, xs ω)),
        condDistrib (fun ω => θ ω + ε ω) (fun ω => priceFn (θ ω, xs ω)) P p =
          gaussianReal (mU p) vU) ∧
      ∀ p d : ℝ, gsCondLoss (gaussianReal (mU p) vU) a W₀ p (demU p) ≤
        gsCondLoss (gaussianReal (mU p) vU) a W₀ p d

/-- The conditional variance $\operatorname{Var}(f \mid m) =
\mathbb{E}[(f - \mathbb{E}[f \mid m])^2 \mid m]$. -/
def condVariance {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ)
    (m : MeasurableSpace Ω) : Ω → ℝ :=
  condExp m P fun ω => (f ω - condExp m P f ω) ^ 2

/-- $\operatorname{Var}(u \mid w_\lambda)$ in the Gaussian model: $\sigma_\theta^2 +
\sigma_\varepsilon^2$ for $\lambda = 0$, and $\sigma_\varepsilon^2 + \sigma_\theta^2 k^2
\sigma_x^2 / (\sigma_\theta^2 + k^2 \sigma_x^2)$ with $k = a \sigma_\varepsilon^2 / \lambda$ for
$\lambda > 0$. -/
def gsCondVar (a vθ vε vx lam : ℝ) : ℝ :=
  if lam = 0 then vθ + vε
  else vε + vθ * (a * vε / lam) ^ 2 * vx / (vθ + (a * vε / lam) ^ 2 * vx)

/-- $\gamma(\lambda) = e^{ac} \sqrt{\operatorname{Var}(u \mid \theta) /
\operatorname{Var}(u \mid w_\lambda)}$, written as $e^{ac} \exp(\frac12 \log(\cdot))$, with
$\operatorname{Var}(u \mid \theta) = \sigma_\varepsilon^2$. -/
def gsGamma (a c vθ vε vx lam : ℝ) : ℝ :=
  Real.exp (a * c) * Real.exp (Real.log (vε / gsCondVar a vθ vε vx lam) / 2)

/-- An overall equilibrium $\lambda^* \in [0, 1]$: $\gamma(\lambda^*) = 1$ if
$0 < \lambda^* < 1$, $\gamma(0) \ge 1$ if $\lambda^* = 0$, and $\gamma(1) \le 1$ if
$\lambda^* = 1$. -/
def IsGSOverallEquilibrium (γ : ℝ → ℝ) (lam : ℝ) : Prop :=
  lam ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < lam → lam < 1 → γ lam = 1) ∧ (lam = 0 → 1 ≤ γ 0) ∧
    (lam = 1 → γ 1 ≤ 1)

/-- **Grossman–Stiglitz Impossibility of Informationally Efficient Markets.** Let
$\theta \sim N(\bar\theta, \sigma_\theta^2)$, $\varepsilon \sim N(0, \sigma_\varepsilon^2)$ and
supply $x \sim N(\bar{x}, \sigma_x^2)$ be independent, $\sigma_\theta^2, \sigma_\varepsilon^2 > 0$,
$a > 0$, $c > 0$, and $w_\lambda = \theta - (a \sigma_\varepsilon^2 / \lambda)(x - \bar{x})$.

0. The conditional variances are constants: $\operatorname{Var}(u \mid w_\lambda)$ is given by
   gsCondVar for $\lambda \in (0, 1]$, $\operatorname{Var}(u) = \sigma_\theta^2 +
   \sigma_\varepsilon^2$ (the uninformative $w_0$), and
   $\operatorname{Var}(u \mid \theta) = \sigma_\varepsilon^2$.
1. For $\lambda \in (0, 1]$ there is a rational expectations equilibrium whose price function is
   $\alpha + \beta w_\lambda$ with $\beta \ne 0$, and for $\lambda = 0$ one whose price is a
   function of $x$ alone; in it, $\mathbb{E} V(W_I) / \mathbb{E} V(W_U) = \gamma(\lambda)$.
2. If $\sigma_x^2 = 0$ and $c < \frac{1}{2a} \log(1 + \sigma_\theta^2 / \sigma_\varepsilon^2)$,
   there is no overall equilibrium.
3. If $\sigma_x^2 > 0$, $\gamma$ is continuous and strictly increasing on $[0, 1]$, there is
   exactly one overall equilibrium, and for $\lambda^* > 0$ a price $\alpha + \beta
   w_{\lambda^*}$ does not reveal $\theta$.

Sources: S. J. Grossman and J. E. Stiglitz, "On the Impossibility of Informationally Efficient
Markets", Amer. Econom. Rev. 70 (1980) 393–408; S. J. Grossman, "On the Efficiency of
Competitive Stock Markets Where Trades Have Diverse Information", J. Finance 31 (1976) 573–585,
https://doi.org/10.1111/j.1540-6261.1976.tb01907.x; M. K. Brunnermeier, Asset Pricing under
Asymmetric Information, Oxford University Press (2001),
https://doi.org/10.1093/0198296983.001.0001. -/
theorem_wanted grossman_stiglitz_impossibility {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (θ ε xs : Ω → ℝ) (θbar xbar a c W₀ : ℝ)
    (vθ vε vx : ℝ≥0) (hθ : Measurable θ) (hε : Measurable ε) (hx : Measurable xs)
    (hθlaw : P.map θ = gaussianReal θbar vθ) (hεlaw : P.map ε = gaussianReal 0 vε)
    (hxlaw : P.map xs = gaussianReal xbar vx) (hind₁ : IndepFun θ ε P)
    (hind₂ : IndepFun (fun ω => (θ ω, ε ω)) xs P) (hvθ : 0 < vθ) (hvε : 0 < vε) (ha : 0 < a)
    (hc : 0 < c) :
    (∀ lam ∈ Set.Ioc (0 : ℝ) 1, condVariance P (fun ω => θ ω + ε ω)
        (MeasurableSpace.comap (fun ω => θ ω - a * vε / lam * (xs ω - xbar)) inferInstance)
        =ᵐ[P] fun _ => gsCondVar a vθ vε vx lam) ∧
    condVariance P (fun ω => θ ω + ε ω) ⊥ =ᵐ[P] (fun _ => gsCondVar a vθ vε vx 0) ∧
    condVariance P (fun ω => θ ω + ε ω) (MeasurableSpace.comap θ inferInstance)
      =ᵐ[P] (fun _ => (vε : ℝ)) ∧
    (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∃ (priceFn demI : ℝ × ℝ → ℝ) (demU : ℝ → ℝ),
      IsGSRationalExpectationsEquilibrium P θ ε xs θbar vε a c W₀ lam priceFn demI demU ∧
      (0 < lam → ∃ α β : ℝ, β ≠ 0 ∧ ∀ th x : ℝ,
        priceFn (th, x) = α + β * (th - a * vε / lam * (x - xbar))) ∧
      (lam = 0 → ∃ g : ℝ → ℝ, Measurable g ∧ ∀ th x : ℝ, priceFn (th, x) = g x) ∧
      gsUninformedLoss P θ ε xs a W₀ priceFn demU < ∞ ∧
      gsInformedLoss P θ ε xs a c W₀ priceFn demI =
        ENNReal.ofReal (gsGamma a c vθ vε vx lam) * gsUninformedLoss P θ ε xs a W₀ priceFn demU) ∧
    (vx = 0 → c < Real.log (1 + vθ / vε) / (2 * a) →
      ¬ ∃ lam, IsGSOverallEquilibrium (gsGamma a c vθ vε vx) lam) ∧
    (0 < vx → ContinuousOn (gsGamma a c vθ vε vx) (Set.Icc 0 1) ∧
      StrictMonoOn (gsGamma a c vθ vε vx) (Set.Icc 0 1) ∧
      (∃! lam, IsGSOverallEquilibrium (gsGamma a c vθ vε vx) lam) ∧
      ∀ lam, IsGSOverallEquilibrium (gsGamma a c vθ vε vx) lam → 0 < lam →
        ∀ (α β : ℝ), β ≠ 0 → ¬ ∃ g : ℝ → ℝ, Measurable g ∧
          θ =ᵐ[P] fun ω => g (α + β * (θ ω - a * vε / lam * (xs ω - xbar))))

/-- An information economy with finite state space $S$, $n$ agents and $\ell$ commodities:
a common prior $\pi$, information partitions given by cells $\mathcal{P}_i(s)$, state-contingent
endowments $e_i$ and state-dependent utilities $v_i(z, s)$. -/
structure InformationEconomy (S : Type*) (n ℓ : ℕ) where
  /-- The common prior $\pi$. -/
  prior : S → ℝ
  /-- The cell $\mathcal{P}_i(s)$ of agent $i$'s partition containing $s$. -/
  cell : Fin n → S → Set S
  /-- The endowment $e_i(s)$. -/
  endow : Fin n → S → Fin ℓ → ℝ
  /-- The utility $v_i(z, s)$ of bundle $z$ in state $s$. -/
  util : Fin n → (Fin ℓ → ℝ) → S → ℝ

/-- The nonnegative orthant $\mathbb{R}^\ell_+$. -/
def nonnegOrthant (ℓ : ℕ) : Set (Fin ℓ → ℝ) := {z | ∀ h, 0 ≤ z h}

/-- Well-formedness: $\pi > 0$ with $\sum_s \pi(s) = 1$; each $\mathcal{P}_i$ is a partition;
$e_i$ takes values in $\mathbb{R}^\ell_+$ and is constant on cells of $\mathcal{P}_i$; and each
$v_i(\cdot, s)$ is continuous and concave on $\mathbb{R}^\ell_+$. -/
def InformationEconomy.IsValid {S : Type*} [Fintype S] {n ℓ : ℕ}
    (E : InformationEconomy S n ℓ) : Prop :=
  (∀ s, 0 < E.prior s) ∧ ∑ s, E.prior s = 1 ∧ (∀ i s, s ∈ E.cell i s) ∧
    (∀ i s t, t ∈ E.cell i s → E.cell i t = E.cell i s) ∧
    (∀ i s, E.endow i s ∈ nonnegOrthant ℓ) ∧
    (∀ i s t, t ∈ E.cell i s → E.endow i t = E.endow i s) ∧
    ∀ i s, ContinuousOn (fun z => E.util i z s) (nonnegOrthant ℓ) ∧
      ConcaveOn ℝ (nonnegOrthant ℓ) fun z => E.util i z s

/-- The cell $\mathcal{M}(s)$ of the meet: the smallest set containing $s$ that is a union of
cells of every $\mathcal{P}_i$. -/
def InformationEconomy.meetCell {S : Type*} {n ℓ : ℕ} (E : InformationEconomy S n ℓ) (s : S) :
    Set S :=
  ⋂₀ {A | s ∈ A ∧ ∀ i, ∀ t ∈ A, E.cell i t ⊆ A}

/-- Ex ante expected utility $U_i(x) = \sum_s \pi(s) v_i(x(s), s)$. -/
def InformationEconomy.exAnte {S : Type*} [Fintype S] {n ℓ : ℕ} (E : InformationEconomy S n ℓ)
    (i : Fin n) (x : S → Fin ℓ → ℝ) : ℝ :=
  ∑ s, E.prior s * E.util i (x s) s

/-- Interim expected utility
$U_i(x \mid C) = \pi(C)^{-1} \sum_{s \in C} \pi(s) v_i(x(s), s)$. -/
def InformationEconomy.interim {S : Type*} [Fintype S] {n ℓ : ℕ}
    (E : InformationEconomy S n ℓ) (i : Fin n) (x : S → Fin ℓ → ℝ) (C : Set S) : ℝ :=
  (∑ s, C.indicator (fun s => E.prior s * E.util i (x s) s) s) / ∑ s, C.indicator E.prior s

/-- A feasible allocation: $y_i(s) \in \mathbb{R}^\ell_+$ and
$\sum_i y_i(s) = \sum_i e_i(s)$ for every state $s$. -/
def InformationEconomy.IsFeasible {S : Type*} {n ℓ : ℕ} (E : InformationEconomy S n ℓ)
    (y : Fin n → S → Fin ℓ → ℝ) : Prop :=
  (∀ i s, y i s ∈ nonnegOrthant ℓ) ∧ ∀ s, ∑ i, y i s = ∑ i, E.endow i s

/-- The endowment is ex ante Pareto optimal: no feasible allocation makes every agent weakly
better off ex ante and some agent strictly better off. -/
def InformationEconomy.EndowIsParetoOptimal {S : Type*} [Fintype S] {n ℓ : ℕ}
    (E : InformationEconomy S n ℓ) : Prop :=
  ¬ ∃ y, E.IsFeasible y ∧ (∀ i, E.exAnte i (E.endow i) ≤ E.exAnte i (y i)) ∧
    ∃ i, E.exAnte i (E.endow i) < E.exAnte i (y i)

/-- **Milgrom–Stokey No-Trade Theorem.** In a valid information economy with an ex ante Pareto
optimal endowment, let $t$ be a trade ($e + t$ feasible) and $s_0$ a state at which the event
$A$ that $t$ is acceptable to every agent ($U_i(e_i + t_i \mid \mathcal{P}_i(s)) \ge
U_i(e_i \mid \mathcal{P}_i(s))$) is common knowledge: $\mathcal{M}(s_0) \subseteq A$. Then every
agent is indifferent on $\mathcal{M}(s_0)$; and if every $v_i(\cdot, s)$ is strictly concave,
$t_i(s) = 0$ for every $i$ and every $s \in \mathcal{M}(s_0)$.

Source: P. Milgrom and N. Stokey, "Information, trade and common knowledge", J. Econom. Theory
26 (1982) 17–27, https://doi.org/10.1016/0022-0531(82)90046-1. -/
theorem_wanted milgrom_stokey_no_trade {S : Type*} [Fintype S] {n ℓ : ℕ}
    (E : InformationEconomy S n ℓ) (hE : E.IsValid) (hpo : E.EndowIsParetoOptimal)
    (t : Fin n → S → Fin ℓ → ℝ) (ht : E.IsFeasible fun i s => E.endow i s + t i s) (s₀ : S)
    (hck : ∀ s ∈ E.meetCell s₀, ∀ i, E.interim i (E.endow i) (E.cell i s) ≤
      E.interim i (fun s' => E.endow i s' + t i s') (E.cell i s)) :
    (∀ i, ∀ s ∈ E.meetCell s₀, E.interim i (fun s' => E.endow i s' + t i s') (E.cell i s) =
      E.interim i (E.endow i) (E.cell i s)) ∧
    ((∀ i s, StrictConcaveOn ℝ (nonnegOrthant ℓ) fun z => E.util i z s) →
      ∀ i, ∀ s ∈ E.meetCell s₀, t i s = 0)

end

end WantedExt.Economics.TatonnementInformationalEfficiencyWanted
