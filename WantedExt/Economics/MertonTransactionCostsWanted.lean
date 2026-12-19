/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Order.Cadlag

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace WantedExt.Economics.MertonTransactionCostsWanted

/-- **Processes.** A process on a sample space $\Omega$ is a real-valued function $X$ of time
$t \in [0, \infty)$ and $\omega \in \Omega$, written $X_t(\omega)$. -/
abbrev Process (Ω : Type*) := ℝ≥0 → Ω → ℝ

/-- **Time measure.** The measure $dt$ on $[0, \infty)$: Lebesgue measure on $\mathbb R$ pulled
back along the inclusion $[0, \infty) \to \mathbb R$. -/
def timeMeasure : Measure ℝ≥0 :=
  Measure.comap (fun t : ℝ≥0 ↦ (t : ℝ)) volume

/-- **Trading plans.** A trading plan on $\Omega$ consists of four processes, the bond holdings
$\varphi^0$, the stock holdings $\varphi^1$, the cumulative purchases $\varphi^\uparrow$ and the
cumulative sales $\varphi^\downarrow$, together with, for each $\omega \in \Omega$, a measure
$\nu_{\varphi^\uparrow}(\omega)$ and a measure $\nu_{\varphi^\downarrow}(\omega)$ on
$[0, \infty)$, the increment measures of the purchases and of the sales. It imposes no
condition; `IsTradingStrategy` states the conditions on it. -/
structure TradingPlan (Ω : Type*) where
  bond : Process Ω
  stock : Process Ω
  purchase : Process Ω
  sale : Process Ω
  purchaseMeasure : Ω → Measure ℝ≥0
  saleMeasure : Ω → Measure ℝ≥0

/-- **Increasing trade processes.** A path $u : [0, \infty) \to \mathbb R$ with a measure $\nu$ on
$[0, \infty)$ is an increasing trade when $u$ is nondecreasing, $u_0 = 0$, and for every
$T \ge 0$: $\nu([0, T]) < \infty$, $\nu([0, T)) = u_{T-}$ and $\nu([0, T]) = u_{T+}$, where
$u_{T-}$ and $u_{T+}$ are the left and right limits of $u$ at $T$ and, at $T = 0$, the left
limit is the value $u_0$. Negative values of $u_{T\pm}$, which cannot occur here, would count
as $0$. -/
def IsIncreasingTrade (u : ℝ≥0 → ℝ) (ν : Measure ℝ≥0) : Prop :=
  Monotone u ∧ u 0 = 0 ∧ ∀ T,
    ν (Icc 0 T) < ∞ ∧
    ν (Ico 0 T) = ENNReal.ofReal (Function.leftLim u T) ∧
    ν (Icc 0 T) = ENNReal.ofReal (Function.rightLim u T)

/-- **Trading strategies.** On a probability space with measure $P$ and filtration
$\mathcal F$, a trading plan $\varphi = (\varphi^0, \varphi^1, \varphi^\uparrow,
\varphi^\downarrow, \nu_{\varphi^\uparrow}, \nu_{\varphi^\downarrow})$ is a trading strategy
when $\varphi^0$, $\varphi^1$, $\varphi^\uparrow$ and $\varphi^\downarrow$ are predictable and,
$P$-almost surely: $\varphi^0$ and $\varphi^1$ have finite variation on every compact interval
$[0, T]$; $(\varphi^\uparrow, \nu_{\varphi^\uparrow})$ and $(\varphi^\downarrow,
\nu_{\varphi^\downarrow})$ are increasing trades (`IsIncreasingTrade`);
$\varphi^1_t = \varphi^1_0 + \varphi^\uparrow_t - \varphi^\downarrow_t$ for all $t$; and
$\operatorname{Var}_{[s,t]}(\varphi^1) = \varphi^\uparrow_t - \varphi^\uparrow_s +
\varphi^\downarrow_t - \varphi^\downarrow_s$ for all $s \le t$. No right-continuity is
required. -/
def IsTradingStrategy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (φ : TradingPlan Ω) : Prop :=
  IsStronglyPredictable 𝓕 φ.bond ∧ IsStronglyPredictable 𝓕 φ.stock ∧
  IsStronglyPredictable 𝓕 φ.purchase ∧ IsStronglyPredictable 𝓕 φ.sale ∧
  ∀ᵐ ω ∂P,
    (∀ T, BoundedVariationOn (fun t ↦ φ.bond t ω) (Icc 0 T) ∧
      BoundedVariationOn (fun t ↦ φ.stock t ω) (Icc 0 T)) ∧
    IsIncreasingTrade (fun t ↦ φ.purchase t ω) (φ.purchaseMeasure ω) ∧
    IsIncreasingTrade (fun t ↦ φ.sale t ω) (φ.saleMeasure ω) ∧
    (∀ t, φ.stock t ω = φ.stock 0 ω + φ.purchase t ω - φ.sale t ω) ∧
    ∀ s t, s ≤ t →
      eVariationOn (fun r ↦ φ.stock r ω) (Icc s t) =
        ENNReal.ofReal (φ.purchase t ω - φ.purchase s ω +
          φ.sale t ω - φ.sale s ω)

/-- **Consumption rates.** On a probability space with measure $P$ and filtration $\mathcal F$, a
process $c$ is a consumption rate when it is jointly measurable in $(t, \omega)$ and adapted,
and $P$-almost surely $c_t \ge 0$ for all $t$ and $c$ is integrable on every compact interval
$[0, T]$ with respect to $dt$ (`timeMeasure`). -/
def IsConsumptionRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (c : Process Ω) : Prop :=
  Measurable (Function.uncurry c) ∧ StronglyAdapted 𝓕 c ∧
  ∀ᵐ ω ∂P, (∀ t, 0 ≤ c t ω) ∧
    ∀ T, IntegrableOn (fun t ↦ c t ω) (Icc 0 T) timeMeasure

/-- **Trade integral.** For a price path $p$, an increasing path $u$ with increment measure $\nu$
and a time $T \ge 0$, the value
$$\mathcal I_T(p, u) = \int_{[0,T)} p_{t-}\, d\nu(t) + p_{T-}\,(u_T - u_{T-}),$$
where $p_{t-}$ and $u_{T-}$ are left limits, taken to be the value at time $0$ when $t$ or $T$
is $0$. The integral is taken to be $0$ when its integrand is not $\nu$-integrable. -/
def tradeIntegral (price u : ℝ≥0 → ℝ) (ν : Measure ℝ≥0) (T : ℝ≥0) : ℝ :=
  (∫ t in Ico 0 T, Function.leftLim price t ∂ν) +
    Function.leftLim price T * (u T - Function.leftLim u T)

/-- **Self-financing.** For bid and ask prices $\underline S$ and $\bar S$, a trading plan
$\varphi$ and a consumption rate $c$, the pair $(\varphi, c)$ is self-financing when,
$P$-almost surely, for every $T \ge 0$: $t \mapsto \underline S_{t-}$ is
$\nu_{\varphi^\downarrow}$-integrable on $[0, T)$, $t \mapsto \bar S_{t-}$ is
$\nu_{\varphi^\uparrow}$-integrable on $[0, T)$, and
$$\varphi^0_T = \varphi^0_0 + \mathcal I_T(\underline S, \varphi^\downarrow)
- \mathcal I_T(\bar S, \varphi^\uparrow) - \int_{[0,T]} c_t\, dt,$$
with $\mathcal I_T$ the trade integral (`tradeIntegral`). -/
def IsSelfFinancing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (bid ask : Process Ω) (φ : TradingPlan Ω) (c : Process Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ T,
    IntegrableOn (Function.leftLim (fun t ↦ bid t ω)) (Ico 0 T)
      (φ.saleMeasure ω) ∧
    IntegrableOn (Function.leftLim (fun t ↦ ask t ω)) (Ico 0 T)
      (φ.purchaseMeasure ω) ∧
    φ.bond T ω = φ.bond 0 ω +
      tradeIntegral (fun t ↦ bid t ω) (fun t ↦ φ.sale t ω) (φ.saleMeasure ω) T -
      tradeIntegral (fun t ↦ ask t ω) (fun t ↦ φ.purchase t ω)
        (φ.purchaseMeasure ω) T -
      ∫ t in Icc 0 T, c t ω ∂timeMeasure

/-- **Liquidation value.** For bid and ask prices $\underline S$ and $\bar S$ and a trading plan
$\varphi$, the process $V_t(\varphi) = \varphi^0_t + (\varphi^1_t)^+ \underline S_t -
(\varphi^1_t)^- \bar S_t$, where $x^+ = \max(x, 0)$ and $x^- = \max(-x, 0)$. -/
def liquidationValue {Ω : Type*} (bid ask : Process Ω) (φ : TradingPlan Ω) :
    Process Ω :=
  fun t ω ↦ φ.bond t ω + max (φ.stock t ω) 0 * bid t ω -
    max (-φ.stock t ω) 0 * ask t ω

/-- **Frictionless value.** For a price $\tilde S$ and a trading plan $\varphi$, the process
$\varphi^0_t + \varphi^1_t \tilde S_t$. -/
def frictionlessValue {Ω : Type*} (price : Process Ω) (φ : TradingPlan Ω) :
    Process Ω :=
  fun t ω ↦ φ.bond t ω + φ.stock t ω * price t ω

/-- **Admissible pairs with transaction costs.** For initial holdings $(\eta_B, \eta_S)$ and bid
and ask prices $\underline S$ and $\bar S$, a trading plan $\varphi$ and a process $c$ form an
admissible pair when $\varphi$ is a trading strategy (`IsTradingStrategy`), $c$ is a
consumption rate (`IsConsumptionRate`), $(\varphi, c)$ is self-financing for
$(\underline S, \bar S)$ (`IsSelfFinancing`), and $P$-almost surely
$(\varphi^0_0, \varphi^1_0) = (\eta_B, \eta_S)$ and the liquidation value
$\varphi^0_t + (\varphi^1_t)^+ \underline S_t - (\varphi^1_t)^- \bar S_t$ is nonnegative for
all $t$. -/
def IsAdmissible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ηB ηS : ℝ)
    (bid ask : Process Ω) (φ : TradingPlan Ω) (c : Process Ω) : Prop :=
  IsTradingStrategy P 𝓕 φ ∧ IsConsumptionRate P 𝓕 c ∧
  IsSelfFinancing P bid ask φ c ∧
  ∀ᵐ ω ∂P, φ.bond 0 ω = ηB ∧ φ.stock 0 ω = ηS ∧
    ∀ t, 0 ≤ liquidationValue bid ask φ t ω

/-- **Admissible pairs without transaction costs.** For initial holdings $(\eta_B, \eta_S)$ and
a frictionless price $\tilde S$, a trading plan $\varphi$ and a process $c$ form an admissible
pair when $\varphi$ is a trading strategy, $c$ is a consumption rate, $(\varphi, c)$ is
self-financing with bid and ask both equal to $\tilde S$, and $P$-almost surely
$(\varphi^0_0, \varphi^1_0) = (\eta_B, \eta_S)$ and $\varphi^0_t + \varphi^1_t \tilde S_t \ge 0$
for all $t$. -/
def IsAdmissibleFree {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ηB ηS : ℝ)
    (price : Process Ω) (φ : TradingPlan Ω) (c : Process Ω) : Prop :=
  IsTradingStrategy P 𝓕 φ ∧ IsConsumptionRate P 𝓕 c ∧
  IsSelfFinancing P price price φ c ∧
  ∀ᵐ ω ∂P, φ.bond 0 ω = ηB ∧ φ.stock 0 ω = ηS ∧
    ∀ t, 0 ≤ frictionlessValue price φ t ω

/-- **Discounted log-utility rate.** For a discount rate $\delta$ and a process $c$, the
extended-real value $e^{-\delta t} \log c_t(\omega)$, with $\log 0 = -\infty$; a negative value
of $c_t(\omega)$ is read as $0$. -/
def discountedLog {Ω : Type*} (δ : ℝ) (c : Process Ω) (t : ℝ≥0) (ω : Ω) : EReal :=
  (Real.exp (-δ * (t : ℝ)) : EReal) * ENNReal.log (ENNReal.ofReal (c t ω))

/-- **Expected discounted log-utility.** For a probability measure $P$, a discount rate
$\delta$ and a process $c$, the extended-real value
$E \int_0^\infty e^{-\delta t} \log c_t\, dt$ computed from the positive and negative parts of
$e^{-\delta t} \log c_t$, each integrated over $dt$ and then over $P$: it is the expected
positive part minus the expected negative part, and $-\infty$ whenever the expected negative part
is infinite, including when both parts are infinite. -/
def expectedUtility {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (δ : ℝ) (c : Process Ω) : EReal :=
  let positive := ∫⁻ ω, ∫⁻ t, (discountedLog δ c t ω).toENNReal ∂timeMeasure ∂P
  let negative := ∫⁻ ω, ∫⁻ t, (-discountedLog δ c t ω).toENNReal ∂timeMeasure ∂P
  if negative = ∞ then ⊥ else positive.toEReal - negative.toEReal

/-- **Optimal pairs.** For a discount rate $\delta$ and a set of admissible pairs, $(\varphi, c)$
is optimal when it is admissible and its expected utility (`expectedUtility`) is at least that
of every admissible pair. -/
def IsOptimal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (δ : ℝ)
    (admissible : TradingPlan Ω → Process Ω → Prop)
    (φ : TradingPlan Ω) (c : Process Ω) : Prop :=
  admissible φ c ∧ ∀ ψ d, admissible ψ d →
    expectedUtility P δ d ≤ expectedUtility P δ c

/-- **Maximal expected utility.** For a discount rate $\delta$ and a set of admissible pairs, the
supremum in the extended reals of the expected utilities (`expectedUtility`) of the admissible
pairs; it is $-\infty$ when there is none. -/
def maximalUtility {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (δ : ℝ)
    (admissible : TradingPlan Ω → Process Ω → Prop) : EReal :=
  sSup {u | ∃ φ c, admissible φ c ∧ u = expectedUtility P δ c}

/-- **Local martingales.** On a probability space with measure $P$ and filtration
$\mathcal F$, a process $M$ is a local martingale when it is adapted, $P$-almost surely
càdlàg, and there are stopping times $\tau_n$, $n \in \mathbb N$, with values in
$[0, \infty]$, such that $P$-almost surely $\tau_n$ is nondecreasing in $n$ and every
$T \ge 0$ satisfies $T \le \tau_n$ for some $n$, and each stopped process $M^{\tau_n}$ is a
martingale with $M^{\tau_n}_t$ integrable for every $t$. -/
def IsLocalMartingale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (M : Process Ω) : Prop :=
  StronglyAdapted 𝓕 M ∧ (∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω)) ∧
  ∃ τ : ℕ → Ω → WithTop ℝ≥0,
    (∀ n, IsStoppingTime 𝓕 (τ n)) ∧
    (∀ᵐ ω ∂P, Monotone (fun n ↦ τ n ω) ∧
      ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) ≤ τ n ω) ∧
    ∀ n, Martingale (stoppedProcess M (τ n)) 𝓕 P ∧
      ∀ t, Integrable (stoppedProcess M (τ n) t) P

/-- **Semimartingales.** On a probability space with measure $P$ and filtration $\mathcal F$, a
process $\tilde S$ is a semimartingale when it is adapted and $P$-almost surely càdlàg, and
there are a local martingale $M$ (`IsLocalMartingale`) and an adapted process $A$ such that,
$P$-almost surely, $A$ is càdlàg, has finite variation on every compact interval $[0, T]$, and
$\tilde S_t = M_t + A_t$ for all $t$. -/
def IsSemimartingale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (price : Process Ω) : Prop :=
  StronglyAdapted 𝓕 price ∧ (∀ᵐ ω ∂P, IsCadlag (fun t ↦ price t ω)) ∧
  ∃ M A : Process Ω, IsLocalMartingale P 𝓕 M ∧ StronglyAdapted 𝓕 A ∧
    ∀ᵐ ω ∂P, IsCadlag (fun t ↦ A t ω) ∧
      (∀ T, BoundedVariationOn (fun t ↦ A t ω) (Icc 0 T)) ∧
      ∀ t, price t ω = M t ω + A t ω

/-- **Shadow price processes.** For initial holdings $(\eta_B, \eta_S)$, a discount rate
$\delta$ and bid and ask prices $\underline S$ and $\bar S$, a process $\tilde S$ is a shadow
price when it is a semimartingale (`IsSemimartingale`), $P$-almost surely
$\underline S_t \le \tilde S_t \le \bar S_t$ for all $t$, and the maximal expected utility
(`maximalUtility`) over admissible pairs for the frictionless price $\tilde S$
(`IsAdmissibleFree`) equals that over admissible pairs with transaction costs
(`IsAdmissible`). -/
def IsShadowPrice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ηB ηS δ : ℝ)
    (bid ask price : Process Ω) : Prop :=
  IsSemimartingale P 𝓕 price ∧
  (∀ᵐ ω ∂P, ∀ t, bid t ω ≤ price t ω ∧ price t ω ≤ ask t ω) ∧
  maximalUtility P δ (IsAdmissibleFree P 𝓕 ηB ηS price) =
    maximalUtility P δ (IsAdmissible P 𝓕 ηB ηS bid ask)

/-- **Data of the Merton problem.** Processes for the bond, the stock price $S$, the bid
$\underline S$ and the ask $\bar S$, together with a set of admissible pairs, a set of optimal
pairs and a set of shadow price processes. It imposes no condition; the statement
`mertonTransactionCostsProblem` determines its fields. -/
structure MertonProblemData (Ω : Type*) where
  bond : Process Ω
  stock : Process Ω
  bid : Process Ω
  ask : Process Ω
  admissible : TradingPlan Ω → Process Ω → Prop
  optimal : TradingPlan Ω → Process Ω → Prop
  isShadow : Process Ω → Prop

/-- **Merton problem with proportional transaction costs.** On a complete probability space
with a complete, right-continuous filtration, `W` is Brownian relative to that filtration.
The bond is `1`, `S_t = S₀ exp ((μ - σ²/2)t + σ W_t)`, the bid is `(1 - saleCost)S`,
and the ask is `(1 + purchaseCost)S`, where `S₀, σ, δ > 0`, `ηB, ηS ≥ 0`,
`purchaseCost ≥ 0`, `0 ≤ saleCost < 1`, and the costs are not both zero.

Time ranges over `ℝ≥0`; `dt` is Lebesgue measure pulled back along its inclusion in `ℝ`.
Holdings are predictable processes of finite variation on compact intervals, with no
right-continuity requirement. Purchases `u` and sales `d` are predictable increasing
processes starting at zero, and `φ¹_t = φ¹_0 + u_t - d_t`. They are the Jordan components:
`Var_[s,t](φ¹) = u_t - u_s + d_t - d_s` for every `s ≤ t`, so they do not grow
simultaneously. Their locally finite increment measures satisfy
`ν_u([0,T)) = u_{T-}` and `ν_u([0,T]) = u_{T+}`, and similarly for sales;
at zero the left limit means the initial value. These measures may charge zero.
For any price path `p`, the endpoint-aware trade integral is
`I_T(p,u) = ∫_[0,T) p_{t-} dν_u(t) + p_{T-}(u_T - u_{T-})`.
It retains the actual value at a jump, covers both left and right jumps, and includes
an initial bulk trade in every positive-time balance while keeping time zero pre-trade.
Consumption is jointly measurable, adapted, nonnegative, and integrable on every
compact time interval almost surely. Self-financing means, for all `T` almost surely,
`φ⁰_T = φ⁰_0 + I_T(bid,d) - I_T(ask,u) - ∫_[0,T] c dt`,
with the price integrals integrable. Admissibility additionally requires initial
holdings `(ηB, ηS)` and `φ⁰ + (φ¹)⁺bid - (φ¹)⁻ask ≥ 0` at all times almost surely.

Optimality maximizes `J(c) = E ∫_0^∞ exp(-δt) log(c_t) dt`. Here `log 0 = -∞`;
`J` is the difference of separately integrated nonnegative positive and negative parts,
with `J = -∞` whenever the expected negative part is infinite, even if both are infinite.
A shadow price is an adapted càdlàg semimartingale between bid and ask whose frictionless
utility supremum equals the transaction-cost supremum. Frictionless competitors use the
same predictable finite-variation strategies, the financing condition
`φ⁰_T = φ⁰_0 + I_T(S̃,d) - I_T(S̃,u) - ∫_[0,T] c dt`,
and nonnegative value `φ⁰ + φ¹ S̃` with the same initial endowment. This is the
finite-variation, left-limit-price financing formulation of Remark 2.2, with the same
endpoint convention as the transaction-cost market.
A semimartingale has a decomposition `S̃ = M + A` at all times almost surely, with `M`
an adapted càdlàg local martingale and `A` adapted, càdlàg, and of finite variation on
compact intervals. Local martingales have increasing stopping times `τₙ → ∞` almost
surely such that each stopped process is an integrable martingale.

Source: J. Kallsen and J. Muhle-Karbe, *On using shadow prices in portfolio optimization
with transaction costs*, Sections 2–3, equations (2.1)–(2.5), Definitions 2.1, 2.3, 3.1,
and Remark 2.2; https://doi.org/10.1214/09-AAP648, arXiv:1010.4989v1. -/
def_wanted mertonTransactionCostsProblem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    (W : Process Ω) (hBrownian : IsBrownianReal W P)
    (hAdapted : StronglyAdapted 𝓕 W)
    (hIncrements : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) (borel ℝ)) (𝓕 s) P)
    (S₀ μ σ purchaseCost saleCost ηB ηS δ : ℝ)
    (hS₀ : 0 < S₀) (hσ : 0 < σ) (hPurchase : 0 ≤ purchaseCost)
    (hSale : 0 ≤ saleCost ∧ saleCost < 1) (hCosts : purchaseCost ≠ 0 ∨ saleCost ≠ 0)
    (hηB : 0 ≤ ηB) (hηS : 0 ≤ ηS) (hδ : 0 < δ) :
    {data : MertonProblemData Ω //
      (∀ t ω, data.bond t ω = 1 ∧
        data.stock t ω = S₀ * Real.exp ((μ - σ ^ 2 / 2) * (t : ℝ) + σ * W t ω) ∧
        data.bid t ω = (1 - saleCost) * data.stock t ω ∧
        data.ask t ω = (1 + purchaseCost) * data.stock t ω) ∧
      (∀ φ c, data.admissible φ c ↔ IsAdmissible P 𝓕 ηB ηS data.bid data.ask φ c) ∧
      (∀ φ c, data.optimal φ c ↔ IsOptimal P δ data.admissible φ c) ∧
      ∀ price, data.isShadow price ↔ IsShadowPrice P 𝓕 ηB ηS δ data.bid data.ask price}

end WantedExt.Economics.MertonTransactionCostsWanted
