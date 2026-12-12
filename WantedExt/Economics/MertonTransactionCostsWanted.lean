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

abbrev Process (Ω : Type*) := ℝ≥0 → Ω → ℝ

def timeMeasure : Measure ℝ≥0 :=
  Measure.comap (fun t : ℝ≥0 ↦ (t : ℝ)) volume

structure TradingPlan (Ω : Type*) where
  bond : Process Ω
  stock : Process Ω
  purchase : Process Ω
  sale : Process Ω
  purchaseMeasure : Ω → Measure ℝ≥0
  saleMeasure : Ω → Measure ℝ≥0

def IsIncreasingTrade (u : ℝ≥0 → ℝ) (ν : Measure ℝ≥0) : Prop :=
  Monotone u ∧ u 0 = 0 ∧ ∀ T,
    ν (Icc 0 T) < ∞ ∧
    ν (Ico 0 T) = ENNReal.ofReal (Function.leftLim u T) ∧
    ν (Icc 0 T) = ENNReal.ofReal (Function.rightLim u T)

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

def IsConsumptionRate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (c : Process Ω) : Prop :=
  Measurable (Function.uncurry c) ∧ StronglyAdapted 𝓕 c ∧
  ∀ᵐ ω ∂P, (∀ t, 0 ≤ c t ω) ∧
    ∀ T, IntegrableOn (fun t ↦ c t ω) (Icc 0 T) timeMeasure

def tradeIntegral (price u : ℝ≥0 → ℝ) (ν : Measure ℝ≥0) (T : ℝ≥0) : ℝ :=
  (∫ t in Ico 0 T, Function.leftLim price t ∂ν) +
    Function.leftLim price T * (u T - Function.leftLim u T)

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

def liquidationValue {Ω : Type*} (bid ask : Process Ω) (φ : TradingPlan Ω) :
    Process Ω :=
  fun t ω ↦ φ.bond t ω + max (φ.stock t ω) 0 * bid t ω -
    max (-φ.stock t ω) 0 * ask t ω

def frictionlessValue {Ω : Type*} (price : Process Ω) (φ : TradingPlan Ω) :
    Process Ω :=
  fun t ω ↦ φ.bond t ω + φ.stock t ω * price t ω

def IsAdmissible {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ηB ηS : ℝ)
    (bid ask : Process Ω) (φ : TradingPlan Ω) (c : Process Ω) : Prop :=
  IsTradingStrategy P 𝓕 φ ∧ IsConsumptionRate P 𝓕 c ∧
  IsSelfFinancing P bid ask φ c ∧
  ∀ᵐ ω ∂P, φ.bond 0 ω = ηB ∧ φ.stock 0 ω = ηS ∧
    ∀ t, 0 ≤ liquidationValue bid ask φ t ω

def IsAdmissibleFree {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ηB ηS : ℝ)
    (price : Process Ω) (φ : TradingPlan Ω) (c : Process Ω) : Prop :=
  IsTradingStrategy P 𝓕 φ ∧ IsConsumptionRate P 𝓕 c ∧
  IsSelfFinancing P price price φ c ∧
  ∀ᵐ ω ∂P, φ.bond 0 ω = ηB ∧ φ.stock 0 ω = ηS ∧
    ∀ t, 0 ≤ frictionlessValue price φ t ω

def discountedLog {Ω : Type*} (δ : ℝ) (c : Process Ω) (t : ℝ≥0) (ω : Ω) : EReal :=
  (Real.exp (-δ * (t : ℝ)) : EReal) * ENNReal.log (ENNReal.ofReal (c t ω))

def expectedUtility {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (δ : ℝ) (c : Process Ω) : EReal :=
  let positive := ∫⁻ ω, ∫⁻ t, (discountedLog δ c t ω).toENNReal ∂timeMeasure ∂P
  let negative := ∫⁻ ω, ∫⁻ t, (-discountedLog δ c t ω).toENNReal ∂timeMeasure ∂P
  if negative = ∞ then ⊥ else positive.toEReal - negative.toEReal

def IsOptimal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (δ : ℝ)
    (admissible : TradingPlan Ω → Process Ω → Prop)
    (φ : TradingPlan Ω) (c : Process Ω) : Prop :=
  admissible φ c ∧ ∀ ψ d, admissible ψ d →
    expectedUtility P δ d ≤ expectedUtility P δ c

def maximalUtility {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (δ : ℝ)
    (admissible : TradingPlan Ω → Process Ω → Prop) : EReal :=
  sSup {u | ∃ φ c, admissible φ c ∧ u = expectedUtility P δ c}

def IsLocalMartingale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (M : Process Ω) : Prop :=
  StronglyAdapted 𝓕 M ∧ (∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω)) ∧
  ∃ τ : ℕ → Ω → WithTop ℝ≥0,
    (∀ n, IsStoppingTime 𝓕 (τ n)) ∧
    (∀ᵐ ω ∂P, Monotone (fun n ↦ τ n ω) ∧
      ∀ T : ℝ≥0, ∃ n, (T : WithTop ℝ≥0) ≤ τ n ω) ∧
    ∀ n, Martingale (stoppedProcess M (τ n)) 𝓕 P ∧
      ∀ t, Integrable (stoppedProcess M (τ n) t) P

def IsSemimartingale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (price : Process Ω) : Prop :=
  StronglyAdapted 𝓕 price ∧ (∀ᵐ ω ∂P, IsCadlag (fun t ↦ price t ω)) ∧
  ∃ M A : Process Ω, IsLocalMartingale P 𝓕 M ∧ StronglyAdapted 𝓕 A ∧
    ∀ᵐ ω ∂P, IsCadlag (fun t ↦ A t ω) ∧
      (∀ T, BoundedVariationOn (fun t ↦ A t ω) (Icc 0 T)) ∧
      ∀ t, price t ω = M t ω + A t ω

def IsShadowPrice {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (ηB ηS δ : ℝ)
    (bid ask price : Process Ω) : Prop :=
  IsSemimartingale P 𝓕 price ∧
  (∀ᵐ ω ∂P, ∀ t, bid t ω ≤ price t ω ∧ price t ω ≤ ask t ω) ∧
  maximalUtility P δ (IsAdmissibleFree P 𝓕 ηB ηS price) =
    maximalUtility P δ (IsAdmissible P 𝓕 ηB ηS bid ask)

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
