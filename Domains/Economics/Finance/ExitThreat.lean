/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import MathlibExt.Probability.HalfLineConditionalMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exit by an informed large shareholder as a disciplining device

Admati and Pfleiderer's model of exit, with action-only monitoring. In period 0 a manager
observes the effect `δ̃ ≥ 0` of an action and decides whether to take it (`ã = 1`) or not
(`ã = 0`). In Model B the action lowers the firm's value from `ν` to `ν - δ̃` and gives him a
private benefit `β`; in Model G it raises the value to `ν + δ̃` and costs him `β`. He is paid
`ω₁ P₁ + ω₂ P₂`, where risk-neutral competitive market makers set the prices `P₁` and `P₂` of
periods 1 and 2 to the expected firm value given the public information. In period 1 a large
shareholder observes `ã`, and no investor observes `δ̃`. With probability `θ`, independently of
everything else, she must sell her stake; otherwise she sells exactly when the expected firm
value given `ã` is at most the price at which she would sell, a price that reflects the
information in her sale. In period 1 only her trade is public; in period 2 `ã` and `δ̃` are,
so that `P₂` is the firm value.

`ExitModel` holds the data and the assumptions. For pure strategies (the set of realizations
of `δ̃` at which the manager acts, and the large shareholder's trade after each value of `ã`),
`ExitModel.IsEquilibrium` is the Bayesian Nash equilibrium with the large shareholder, ties
going to acting and to selling, and `ExitModel.IsBenchmarkEquilibrium` is the equilibrium
without her. `ExitModel.agencyCost` is `∫_act δ dμ` in Model B and `∫_{actᶜ} δ dμ` in Model G,
which are `E(δ̃ ã)` and `E(δ̃ (1 - ã))` when `act` is measurable, and
`ExitModel.IsDisciplining` says that a strategy has a lower agency cost than the equilibrium
without the large shareholder.

## Main definitions

* `Domains.Economics.Finance.ExitModel`: the data and assumptions of the model.
* `Domains.Economics.Finance.ExitModel.AgencyProblem`: Model B or Model G.
* `Domains.Economics.Finance.ExitModel.IsEquilibrium`: equilibrium with the large shareholder.
* `Domains.Economics.Finance.ExitModel.IsBenchmarkEquilibrium`: equilibrium without her.
* `Domains.Economics.Finance.ExitModel.agencyCost`,
  `Domains.Economics.Finance.ExitModel.IsDisciplining`: agency cost and discipline.

## Main results

* `Domains.Economics.Finance.ExitModel.isBenchmarkEquilibrium_iff`: in the exit model, without
  the large shareholder, the manager acts exactly when `δ̃ ≤ β / ω₂` in Model B and exactly when
  `δ̃ ≥ β / ω₂` in Model G.
* `Domains.Economics.Finance.ExitModel.interior_cutoffs`: in the exit model with action-only
  monitoring, an equilibrium whose cutoff is below `δ̄` has the large shareholder selling when
  the manager does not act in the shareholders' interest; its cutoff solves the equation of
  its model, which has at most one solution below `δ̄`; the cutoff is below `β / ω₂`, the
  Model B equilibrium is disciplining, and a Model G solution below `δ̄` lies below every
  Model B solution.
* `Domains.Economics.Finance.ExitModel.isEquilibrium_unique_disciplining`: in the exit model with
  action-only monitoring, under the conventions of `ExitModel.IsEquilibrium` for events of
  probability zero, each model has at most one equilibrium; it has a cutoff `x` with
  `0 < x < β / ω₂`, and it is disciplining.

## Conventions

The manager's choice must be optimal at every real `δ`; Admati and Pfleiderer require it for
every realization of `δ̃`. Two conventions settle the cases `p_d = 0` and `Pr(no sale) = 0`, in
the notation of `ExitModel.IsEquilibrium` (events of probability zero when `act` is measurable),
and they are a correction of the source (see `ExitModel.IsEquilibrium`). After an observation
`ã = d` with `p_d = 0` the large shareholder sells: her rule compares `ν p_d + s G_d` with
`(ν + s E_s) p_d` (for a measurable `act`, `E(V; ã = d)` with the price after a sale times
`Pr(ã = d)`), so that such an observation is a tie, which goes to selling. When
`Pr(no sale) = 0`, the price after no sale is `ν`, as `E_ns` is read as `0`.
`ExitModel.isEquilibrium_unique_disciplining` holds under these conventions.

## References

* A. R. Admati and P. Pfleiderer, "The 'Wall Street Walk' and Shareholder Activism: Exit as a
  Form of Voice", *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering of the July 2007
  Stanford GSB Research Paper No. 1918(R2) (the version read): Section 1 (the model and the
  definition of a disciplining equilibrium) and Section 2 (action-only monitoring,
  equations (1)–(10), Proposition 1 and its proof in the appendix).
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace Domains.Economics.Finance

/-- **The Admati–Pfleiderer exit model.** The firm's value `ν` without the action; `β > 0`,
the manager's private benefit of the action in Model B and his private cost of it in Model G;
the weights `ω₁, ω₂ > 0` of the period-1 and period-2 prices in his pay `ω₁ P₁ + ω₂ P₂`; the
probability `θ ∈ (0, 1)` that the large shareholder must sell for liquidity reasons; and the
law `μ` of the action's effect `δ̃`: a probability measure on `ℝ` with `μ {x} = 0` for every
`x`, with support `{x | 0 ≤ x ≤ δ̄}` for an upper end `δ̄` that is a real number or `∞` (the
half-line `[0, ∞)` when `δ̄ = ∞`), and with `∫ |x| dμ < ∞`. Moreover `β / ω₂ < δ̄`.

Admati and Pfleiderer assume that `δ̃` has a continuous distribution `f(·)` with support
`[0, δ̄]`, `δ̄` positive and possibly infinite. Continuity is read here as `μ {x} = 0` for all
`x`. The finite mean is an added assumption; the source uses `E(δ̃)` as a real number (p. 8).

Source: A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering
of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read): Section 1. -/
structure ExitModel where
  /-- The firm's value without the action. -/
  ν : ℝ
  /-- The manager's private benefit of the action (Model B) or private cost (Model G). -/
  β : ℝ
  /-- The weight of the period-1 price in the manager's pay. -/
  ω₁ : ℝ
  /-- The weight of the period-2 price in the manager's pay. -/
  ω₂ : ℝ
  /-- The probability that the large shareholder must sell for liquidity reasons. -/
  θ : ℝ
  /-- The law of the action's effect `δ̃`. -/
  μ : Measure ℝ
  /-- The upper end `δ̄` of the support of `δ̃`, possibly ∞. -/
  δbar : EReal
  /-- `β > 0`. -/
  β_pos : 0 < β
  /-- `ω₁ > 0`. -/
  ω₁_pos : 0 < ω₁
  /-- `ω₂ > 0`. -/
  ω₂_pos : 0 < ω₂
  /-- `θ > 0`. -/
  θ_pos : 0 < θ
  /-- `θ < 1`. -/
  θ_lt_one : θ < 1
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- Every point has probability zero. -/
  nullSingleton : NullSingletonClass μ
  /-- The support of `μ` is `{x | 0 ≤ x ≤ δ̄}`. -/
  support_eq : μ.support = {x : ℝ | 0 ≤ x ∧ (x : EReal) ≤ δbar}
  /-- `δ̃` has a finite mean. -/
  integrable : Integrable (fun x => x) μ
  /-- `β / ω₂ < δ̄`. -/
  cutoff_lt : ((β / ω₂ : ℝ) : EReal) < δbar

namespace ExitModel

instance instIsProbabilityMeasure (m : ExitModel) : IsProbabilityMeasure m.μ :=
  m.isProbabilityMeasure

instance instNullSingletonClass (m : ExitModel) : NullSingletonClass m.μ :=
  m.nullSingleton

/-- **Agency problems of the exit model.** `bad` is Model B: the action changes the firm's value
by `-δ̃` and gives the manager a private benefit `β`. `good` is Model G: it changes the value by
`+δ̃` and costs the manager `β`. -/
inductive AgencyProblem
  | bad
  | good

-- The sign `s` of the action's effect on the firm's value: `-1` in Model B, `1` in Model G.
def AgencyProblem.sign : AgencyProblem → ℝ
  | .bad => -1
  | .good => 1

variable (m : ExitModel)

/-! ### Strategies, prices and payoffs

The manager's strategy is the set `act` of realizations of `δ̃` at which he acts. The large
shareholder's strategy `sell : Bool → Bool` says whether, when not forced to sell, she sells
after observing `ã = d`, where `d = true` means that the manager acted. -/

-- The probability `q_d` that the large shareholder sells after observing `ã = d`: `1` when her
-- rule sells, and `θ`, the probability of a liquidity shock, otherwise.
def saleProb (sell : Bool → Bool) (d : Bool) : ℝ := if sell d then 1 else m.θ

-- `p₁ = μ(act)` and `p₀ = μ(actᶜ)`: `Pr(ã = d)` when `act` is measurable.
def actionProb (act : Set ℝ) : Bool → ℝ
  | true => m.μ.real act
  | false => m.μ.real actᶜ

-- `G₁ = ∫_act δ dμ` and `G₀ = 0`: the expectation of `ã δ̃` on the event `ã = d` when `act` is
-- measurable.
def actionGain (act : Set ℝ) : Bool → ℝ
  | true => ∫ x in act, x ∂m.μ
  | false => 0

-- `Pr(sale) = q₁ p₁ + q₀ p₀`, the probability of a sale when `act` is measurable.
def saleMass (act : Set ℝ) (sell : Bool → Bool) : ℝ :=
  m.saleProb sell true * m.actionProb act true + m.saleProb sell false * m.actionProb act false

-- `Pr(no sale) = (1 - q₁) p₁ + (1 - q₀) p₀`, the probability of no sale when `act` is measurable.
def holdMass (act : Set ℝ) (sell : Bool → Bool) : ℝ :=
  (1 - m.saleProb sell true) * m.actionProb act true +
    (1 - m.saleProb sell false) * m.actionProb act false

-- `E_s = q₁ G₁ / Pr(sale)`: `E(ã δ̃ | sale)` when `act` is measurable.
def expectSale (act : Set ℝ) (sell : Bool → Bool) : ℝ :=
  m.saleProb sell true * m.actionGain act true / m.saleMass act sell

-- `E_ns = (1 - q₁) G₁ / Pr(no sale)`, read as `0` when `Pr(no sale) = 0`: `E(ã δ̃ | no sale)`
-- when `act` is measurable and `Pr(no sale) > 0`.
def expectHold (act : Set ℝ) (sell : Bool → Bool) : ℝ :=
  (1 - m.saleProb sell true) * m.actionGain act true / m.holdMass act sell

-- The period-1 price after a sale, `ν + s E_s`.
def priceSale (P : AgencyProblem) (act : Set ℝ) (sell : Bool → Bool) : ℝ :=
  m.ν + P.sign * m.expectSale act sell

-- The period-1 price after no sale, `ν + s E_ns`.
def priceHold (P : AgencyProblem) (act : Set ℝ) (sell : Bool → Bool) : ℝ :=
  m.ν + P.sign * m.expectHold act sell

-- The period-1 price the manager expects when he takes action `d`, which the large shareholder
-- observes: `q_d P₁(sale) + (1 - q_d) P₁(no sale)`.
def expectedPrice (P : AgencyProblem) (act : Set ℝ) (sell : Bool → Bool) (d : Bool) : ℝ :=
  m.saleProb sell d * m.priceSale P act sell + (1 - m.saleProb sell d) * m.priceHold P act sell

-- The manager's expected payoff `ω₁ π + ω₂ (ν + s d δ) - s d β` when `δ̃ = δ`, he takes action
-- `d` and expects the period-1 price `π`.
def payoff (P : AgencyProblem) (π δ : ℝ) (d : Bool) : ℝ :=
  m.ω₁ * π + m.ω₂ * (m.ν + P.sign * (if d then δ else 0)) - P.sign * (if d then m.β else 0)

-- `ν p_d + s G_d`: `E(V; ã = d)` for the firm's value `V = ν + s ã δ̃` when `act` is measurable.
def valueOn (P : AgencyProblem) (act : Set ℝ) (d : Bool) : ℝ :=
  m.ν * m.actionProb act d + P.sign * m.actionGain act d

/-- **Equilibrium of the exit model with the large shareholder.** In the exit model `m` with
agency problem `P`, let `s = -1` in Model B and `s = 1` in Model G, so that the firm is worth
`V = ν + s ã δ̃`. The manager acts exactly when `δ̃ ∈ act`. When not forced to sell, the large
shareholder sells after observing `ã = d` exactly when `sell d`, where `d = true` means that the
manager acted. Let `q_d = 1` if `sell d` and `q_d = θ` otherwise, `p₁ = μ(act)`,
`p₀ = μ(actᶜ)`, `G₁ = ∫_act δ dμ`, `G₀ = 0`, `Pr(sale) = q₁ p₁ + q₀ p₀`,
`Pr(no sale) = (1 - q₁) p₁ + (1 - q₀) p₀`, `E_s = q₁ G₁ / Pr(sale)` and
`E_ns = (1 - q₁) G₁ / Pr(no sale)`, with `E_ns` read as `0` when `Pr(no sale) = 0`. When `act`
is measurable, `p_d = Pr(ã = d)`, `G₁ = E(ã δ̃)`, `Pr(sale)` and `Pr(no sale)` are the
probabilities of a sale and of no sale, `E_s` is the market's expectation of `ã δ̃` after a sale,
`E_ns` is that after no sale when `Pr(no sale) > 0`, and `ν p_d + s G_d = E(V; ã = d)`. The
period-1 price is `ν + s E_s` after a sale and `ν + s E_ns` after no sale. The profile is an
equilibrium when
* for every real `δ`, `δ ∈ act` exactly when `U(δ, 0) ≤ U(δ, 1)`, where
  `U(δ, d) = ω₁ π_d + ω₂ (ν + s d δ) - s d β` and
  `π_d = q_d (ν + s E_s) + (1 - q_d) (ν + s E_ns)`, so that ties go to acting;
* for each `d`, `sell d` exactly when `ν p_d + s G_d ≤ (ν + s E_s) p_d`, so that ties go to
  selling.

When `act` is measurable and `Pr(ã = d) > 0` the second clause reads
`E(V | ã = d) ≤ ν + s E_s`. The first clause asks for optimality at every real `δ`; Admati and
Pfleiderer require it for every realization of `δ̃`.

Admati and Pfleiderer's version: when not forced to sell, "L chooses to sell her shares if the
expected value of the firm given all her information is smaller than P₁, the price at which she
would exit, where P₁ incorporates the information communicated by the sale", and she sells when
indifferent. Their footnote 9, on additional equilibria of the case `θ = 0`, such as those in
which she never sells or sells only some of her shares: "Eliminating these equilibria would
require restrictions on out-of-equilibrium beliefs. This is not necessary when θ > 0 since in
this case exit always occurs with positive probability."

Correction: two conventions settle the cases `p_d = 0` and `Pr(no sale) = 0`, events of
probability zero when `act` is measurable. (1) After an observation `ã = d` with `p_d = 0` she
sells, as the second clause is then `0 ≤ 0`. (2) When `Pr(no sale) = 0`, the price after no sale
is `ν`, as `E_ns` is read as `0`. They fix her trade and the price in these cases, restrictions
of the kind footnote 9 calls unnecessary when `θ > 0`; they are a correction, since no sale can
have probability zero (`Pr(no sale) = 0` when `q₁ = 1` and `p₀ = 0`).

Source: A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering
of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read): Section 1 and
Section 2, equations (1)–(3) and (6)–(8). -/
def IsEquilibrium (P : AgencyProblem) (act : Set ℝ) (sell : Bool → Bool) : Prop :=
  (∀ δ, δ ∈ act ↔ m.payoff P (m.expectedPrice P act sell false) δ false ≤
      m.payoff P (m.expectedPrice P act sell true) δ true) ∧
    ∀ d, sell d = true ↔ m.valueOn P act d ≤ m.priceSale P act sell * m.actionProb act d

-- The period-1 price without the large shareholder, `ν + s ∫_act δ dμ`: `E(V)` when `act` is
-- measurable.
def benchmarkPrice (P : AgencyProblem) (act : Set ℝ) : ℝ :=
  m.ν + P.sign * ∫ x in act, x ∂m.μ

/-- **Equilibrium of the exit model without the large shareholder.** In the exit model `m` with
agency problem `P`, let `s = -1` in Model B and `s = 1` in Model G. Without the large
shareholder nothing is public in period 1, so the period-1 price is `P₁ = ν + s ∫_act δ dμ`
whatever the manager does; it is `E(V)` when `act` is measurable. The manager's strategy `act`
is an equilibrium when, for every real `δ`, `δ ∈ act` exactly when `U(δ, 0) ≤ U(δ, 1)`, where
`U(δ, d) = ω₁ P₁ + ω₂ (ν + s d δ) - s d β`, so that ties go to acting. Admati and Pfleiderer
require this for every realization of `δ̃`.

Source: A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering
of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read): Section 1. -/
def IsBenchmarkEquilibrium (P : AgencyProblem) (act : Set ℝ) : Prop :=
  ∀ δ, δ ∈ act ↔
    m.payoff P (m.benchmarkPrice P act) δ false ≤ m.payoff P (m.benchmarkPrice P act) δ true

/-- **Agency cost in the exit model.** For the manager's strategy `act`, the set of realizations
of `δ̃` at which he acts: `∫_act δ dμ` in Model B and `∫_{actᶜ} δ dμ` in Model G. When `act` is
measurable these are `E(δ̃ ã)` and `E(δ̃ (1 - ã))`.

Source: A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering
of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read): Section 1. -/
def agencyCost : AgencyProblem → Set ℝ → ℝ
  | .bad, act => ∫ x in act, x ∂m.μ
  | .good, act => ∫ x in actᶜ, x ∂m.μ

/-- **Disciplining strategies in the exit model.** The manager's strategy `act` is disciplining
in Model `P` when its agency cost is lower than that of every equilibrium without the large
shareholder: `agencyCost P act < agencyCost P act₀` whenever `IsBenchmarkEquilibrium P act₀`.

Admati and Pfleiderer's Definition (i) calls an equilibrium with the large shareholder
disciplining when its agency cost is lower than without her.

Source: A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering
of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read): Section 1,
Definition (i). -/
def IsDisciplining (P : AgencyProblem) (act : Set ℝ) : Prop :=
  ∀ act₀, m.IsBenchmarkEquilibrium P act₀ → m.agencyCost P act < m.agencyCost P act₀

/-! ### The law of `δ̃` -/

theorem δbar_pos : 0 < m.δbar :=
  lt_trans (EReal.coe_pos.mpr (div_pos m.β_pos m.ω₂_pos)) m.cutoff_lt

theorem measure_Iio_zero : m.μ (Iio 0) = 0 := by
  refine measure_mono_null (show Iio 0 ⊆ m.μ.supportᶜ from fun x hx hsupp => ?_)
    Measure.measure_compl_support
  rw [m.support_eq] at hsupp
  exact (not_le.mpr hx) hsupp.1

theorem ae_nonneg : ∀ᵐ x ∂m.μ, 0 ≤ x := by
  rw [ae_iff]
  exact measure_mono_null (fun x hx => not_le.mp hx) m.measure_Iio_zero

theorem measure_Iic_eq_zero {x : ℝ} (hx : x ≤ 0) : m.μ (Iic x) = 0 := by
  have h0 : m.μ (Iic 0) = 0 := by
    rw [← measure_congr (Iio_ae_eq_Iic (μ := m.μ))]
    exact m.measure_Iio_zero
  exact measure_mono_null (Iic_subset_Iic.mpr hx) h0

theorem measure_Iio_eq_zero {x : ℝ} (hx : x ≤ 0) : m.μ (Iio x) = 0 :=
  measure_mono_null Iio_subset_Iic_self (m.measure_Iic_eq_zero hx)

theorem measure_Ioo_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (haδ : (a : EReal) < m.δbar) :
    0 < m.μ (Ioo a b) := by
  obtain ⟨y, hay, hyb⟩ :=
    EReal.lt_iff_exists_real_btwn.mp (lt_min (EReal.coe_lt_coe_iff.mpr hab) haδ)
  have hay' : a < y := EReal.coe_lt_coe_iff.mp hay
  have hyb' : y < b := EReal.coe_lt_coe_iff.mp (hyb.trans_le (min_le_left _ _))
  have hy : y ∈ m.μ.support := by
    rw [m.support_eq]
    exact ⟨ha.trans hay'.le, (hyb.trans_le (min_le_right _ _)).le⟩
  exact (Measure.mem_support_iff_forall y).mp hy _ (Ioo_mem_nhds hay' hyb')

theorem measureReal_pos_of_Ioo {s : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (haδ : (a : EReal) < m.δbar) (hs : Ioo a b ⊆ s) : 0 < m.μ.real s :=
  ENNReal.toReal_pos ((m.measure_Ioo_pos ha hab haδ).trans_le (measure_mono hs)).ne'
    (measure_ne_top _ _)

private theorem integrableOn (s : Set ℝ) : IntegrableOn (fun x : ℝ => x) s m.μ :=
  m.integrable.integrableOn

theorem setIntegral_id_nonneg (s : Set ℝ) : 0 ≤ ∫ x in s, x ∂m.μ :=
  setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae m.ae_nonneg)

theorem setIntegral_id_pos {s : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (haδ : (a : EReal) < m.δbar) (hs : Ioo a b ⊆ s) : 0 < ∫ x in s, x ∂m.μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae m.ae_nonneg) (m.integrableOn s)]
  refine (m.measure_Ioo_pos ha hab haδ).trans_le (measure_mono fun x hx => ⟨?_, hs hx⟩)
  exact (ha.trans_lt hx.1).ne'

private theorem measureReal_Iio_eq_Iic (x : ℝ) : m.μ.real (Iio x) = m.μ.real (Iic x) :=
  measureReal_congr Iio_ae_eq_Iic

private theorem measureReal_compl_Iic (x : ℝ) : m.μ.real (Iic x)ᶜ = 1 - m.μ.real (Iic x) := by
  rw [measureReal_compl measurableSet_Iic, probReal_univ]

private theorem measureReal_compl_Ici (x : ℝ) : m.μ.real (Ici x)ᶜ = 1 - m.μ.real (Ici x) := by
  rw [measureReal_compl measurableSet_Ici, probReal_univ]

private theorem measureReal_Iio_add_Ici (x : ℝ) : m.μ.real (Iio x) + m.μ.real (Ici x) = 1 := by
  rw [← compl_Ici, m.measureReal_compl_Ici]
  ring

/-! ### The manager's choice -/

-- The manager's cutoff `(β - ω₁ (q₁ - q₀) (E_s - E_ns)) / ω₂` for a profile.
def cutoff (act : Set ℝ) (sell : Bool → Bool) : ℝ :=
  (m.β - m.ω₁ * (m.saleProb sell true - m.saleProb sell false) *
    (m.expectSale act sell - m.expectHold act sell)) / m.ω₂

theorem payoff_sub_payoff (P : AgencyProblem) (act : Set ℝ) (sell : Bool → Bool) (δ : ℝ) :
    m.payoff P (m.expectedPrice P act sell true) δ true -
        m.payoff P (m.expectedPrice P act sell false) δ false =
      P.sign * (m.ω₂ * (δ - m.cutoff act sell)) := by
  have hω := m.ω₂_pos.ne'
  simp only [payoff, expectedPrice, priceSale, priceHold, cutoff, ite_true, ite_false,
    Bool.false_eq_true]
  field_simp
  ring

theorem payoff_le_iff_bad (act : Set ℝ) (sell : Bool → Bool) (δ : ℝ) :
    m.payoff .bad (m.expectedPrice .bad act sell false) δ false ≤
        m.payoff .bad (m.expectedPrice .bad act sell true) δ true ↔ δ ≤ m.cutoff act sell := by
  rw [← sub_nonneg, m.payoff_sub_payoff, AgencyProblem.sign,
    show -1 * (m.ω₂ * (δ - m.cutoff act sell)) = m.ω₂ * (m.cutoff act sell - δ) by ring,
    mul_nonneg_iff_of_pos_left m.ω₂_pos, sub_nonneg]

theorem payoff_le_iff_good (act : Set ℝ) (sell : Bool → Bool) (δ : ℝ) :
    m.payoff .good (m.expectedPrice .good act sell false) δ false ≤
        m.payoff .good (m.expectedPrice .good act sell true) δ true ↔ m.cutoff act sell ≤ δ := by
  rw [← sub_nonneg, m.payoff_sub_payoff, AgencyProblem.sign, one_mul,
    mul_nonneg_iff_of_pos_left m.ω₂_pos, sub_nonneg]

-- In every equilibrium of Model B the manager acts exactly below a cutoff.
theorem eq_Iic_of_isEquilibrium {act : Set ℝ} {sell : Bool → Bool}
    (h : m.IsEquilibrium .bad act sell) : act = Iic (m.cutoff act sell) := by
  ext δ
  rw [h.1 δ, m.payoff_le_iff_bad, mem_Iic]

-- In every equilibrium of Model G the manager acts exactly above a cutoff.
theorem eq_Ici_of_isEquilibrium {act : Set ℝ} {sell : Bool → Bool}
    (h : m.IsEquilibrium .good act sell) : act = Ici (m.cutoff act sell) := by
  ext δ
  rw [h.1 δ, m.payoff_le_iff_good, mem_Ici]

-- The large shareholder's rule, with `ν` cancelled.
theorem valueOn_le_iff (P : AgencyProblem) (act : Set ℝ) (sell : Bool → Bool) (d : Bool) :
    m.valueOn P act d ≤ m.priceSale P act sell * m.actionProb act d ↔
      P.sign * m.actionGain act d ≤ P.sign * (m.expectSale act sell * m.actionProb act d) := by
  have h : m.priceSale P act sell * m.actionProb act d - m.valueOn P act d =
      P.sign * (m.expectSale act sell * m.actionProb act d) - P.sign * m.actionGain act d := by
    simp only [priceSale, valueOn]
    ring
  rw [← sub_nonneg, h, sub_nonneg]

-- `P₁(sale) Pr(sale) = q₁ (ν p₁ + s G₁) + q₀ (ν p₀ + s G₀)` when `Pr(sale) ≠ 0`: when `act` is
-- measurable, the price after a sale is the expected firm value given a sale.
theorem priceSale_mul_saleMass (P : AgencyProblem) (act : Set ℝ) (sell : Bool → Bool)
    (h : m.saleMass act sell ≠ 0) :
    m.priceSale P act sell * m.saleMass act sell =
      m.saleProb sell true * m.valueOn P act true +
        m.saleProb sell false * m.valueOn P act false := by
  simp only [priceSale, expectSale, valueOn, actionGain]
  field_simp
  simp only [saleMass]
  ring

-- `P₁(no sale) Pr(no sale) = (1 - q₁) (ν p₁ + s G₁) + (1 - q₀) (ν p₀ + s G₀)` when
-- `Pr(no sale) ≠ 0`: when `act` is measurable, the price after no sale is then the expected firm
-- value given no sale.
theorem priceHold_mul_holdMass (P : AgencyProblem) (act : Set ℝ) (sell : Bool → Bool)
    (h : m.holdMass act sell ≠ 0) :
    m.priceHold P act sell * m.holdMass act sell =
      (1 - m.saleProb sell true) * m.valueOn P act true +
        (1 - m.saleProb sell false) * m.valueOn P act false := by
  simp only [priceHold, expectHold, valueOn, actionGain]
  field_simp
  simp only [holdMass]
  ring

theorem saleProb_pos (sell : Bool → Bool) (d : Bool) : 0 < m.saleProb sell d := by
  unfold saleProb
  split_ifs
  exacts [one_pos, m.θ_pos]

theorem saleProb_le_one (sell : Bool → Bool) (d : Bool) : m.saleProb sell d ≤ 1 := by
  unfold saleProb
  split_ifs
  exacts [le_rfl, m.θ_lt_one.le]

/-! ### Without the large shareholder -/

theorem benchmark_payoff_le_iff (P : AgencyProblem) (π δ : ℝ) :
    m.payoff P π δ false ≤ m.payoff P π δ true ↔ 0 ≤ P.sign * (m.ω₂ * δ - m.β) := by
  rw [← sub_nonneg]
  simp only [payoff, ite_true, ite_false, Bool.false_eq_true]
  constructor <;> intro h <;> linarith

theorem isBenchmarkEquilibrium_bad_iff (act : Set ℝ) :
    m.IsBenchmarkEquilibrium .bad act ↔ act = Iic (m.β / m.ω₂) := by
  have key : ∀ δ : ℝ, 0 ≤ AgencyProblem.sign .bad * (m.ω₂ * δ - m.β) ↔ δ ≤ m.β / m.ω₂ := by
    intro δ
    rw [le_div_iff₀ m.ω₂_pos, AgencyProblem.sign]
    constructor <;> intro h <;> linarith
  simp only [IsBenchmarkEquilibrium, benchmark_payoff_le_iff, key]
  constructor
  · intro h
    ext δ
    rw [h δ, mem_Iic]
  · rintro rfl δ
    rfl

theorem isBenchmarkEquilibrium_good_iff (act : Set ℝ) :
    m.IsBenchmarkEquilibrium .good act ↔ act = Ici (m.β / m.ω₂) := by
  have key : ∀ δ : ℝ, 0 ≤ AgencyProblem.sign .good * (m.ω₂ * δ - m.β) ↔ m.β / m.ω₂ ≤ δ := by
    intro δ
    rw [div_le_iff₀ m.ω₂_pos, AgencyProblem.sign]
    constructor <;> intro h <;> linarith
  simp only [IsBenchmarkEquilibrium, benchmark_payoff_le_iff, key]
  constructor
  · intro h
    ext δ
    rw [h δ, mem_Ici]
  · rintro rfl δ
    rfl

/-- **The manager's choice in the exit model without the large shareholder.** In the exit model
`m`, the equilibrium without the large shareholder is unique: the manager acts exactly when
`δ̃ ≤ β / ω₂` in Model B and exactly when `δ̃ ≥ β / ω₂` in Model G, acting in both models when
`δ̃ = β / ω₂`.

Source: A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering
of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read): Section 1. -/
theorem isBenchmarkEquilibrium_iff :
    (∀ act, m.IsBenchmarkEquilibrium .bad act ↔ act = Iic (m.β / m.ω₂)) ∧
      ∀ act, m.IsBenchmarkEquilibrium .good act ↔ act = Ici (m.β / m.ω₂) :=
  ⟨m.isBenchmarkEquilibrium_bad_iff, m.isBenchmarkEquilibrium_good_iff⟩

theorem isDisciplining_bad_iff (act : Set ℝ) :
    m.IsDisciplining .bad act ↔ ∫ x in act, x ∂m.μ < ∫ x in Iic (m.β / m.ω₂), x ∂m.μ := by
  constructor
  · intro h
    exact h _ ((m.isBenchmarkEquilibrium_bad_iff _).mpr rfl)
  · intro h act₀ h₀
    rw [(m.isBenchmarkEquilibrium_bad_iff act₀).mp h₀]
    exact h

theorem isDisciplining_good_iff (act : Set ℝ) :
    m.IsDisciplining .good act ↔ ∫ x in actᶜ, x ∂m.μ < ∫ x in Iio (m.β / m.ω₂), x ∂m.μ := by
  constructor
  · intro h
    have := h _ ((m.isBenchmarkEquilibrium_good_iff _).mpr rfl)
    rwa [agencyCost, agencyCost, compl_Ici] at this
  · intro h act₀ h₀
    rw [(m.isBenchmarkEquilibrium_good_iff act₀).mp h₀, agencyCost, agencyCost, compl_Ici]
    exact h

/-! ### Interior cutoffs under action monitoring -/

-- `E_s(x) = E(δ̃; δ̃ ≤ x) / (θ + (1 - θ) Pr(δ̃ < x))`, the market's expectation of `ã δ̃` after a
-- sale in Model B when the manager acts exactly on `δ̃ ≤ x` and the large shareholder sells
-- exactly when he acts.
def cutoffSaleBad (x : ℝ) : ℝ :=
  (∫ δ in Iic x, δ ∂m.μ) / (m.θ + (1 - m.θ) * m.μ.real (Iio x))

-- `E_s(x) = θ E(δ̃; δ̃ ≥ x) / (θ + (1 - θ) Pr(δ̃ < x))`, the same in Model G when the manager acts
-- exactly on `δ̃ ≥ x` and the large shareholder sells exactly when he does not.
def cutoffSaleGood (x : ℝ) : ℝ :=
  m.θ * (∫ δ in Ici x, δ ∂m.μ) / (m.θ + (1 - m.θ) * m.μ.real (Iio x))

-- `E_ns(x) = E(δ̃ | δ̃ ≥ x) = E(δ̃; δ̃ ≥ x) / Pr(δ̃ ≥ x)`, the market's expectation of `ã δ̃` after
-- no sale in that profile of Model G.
def cutoffHoldGood (x : ℝ) : ℝ :=
  (∫ δ in Ici x, δ ∂m.μ) / m.μ.real (Ici x)

-- `β - (1 - θ) ω₁ E_s(x) - ω₂ x`, the left side of the cutoff equation of Model B.
def cutoffGapBad (x : ℝ) : ℝ :=
  m.β - (1 - m.θ) * m.ω₁ * m.cutoffSaleBad x - m.ω₂ * x

-- `-β + (1 - θ) ω₁ (E_ns(x) - E_s(x)) + ω₂ x`, the left side of the cutoff equation of Model G.
def cutoffGapGood (x : ℝ) : ℝ :=
  -m.β + (1 - m.θ) * m.ω₁ * (m.cutoffHoldGood x - m.cutoffSaleGood x) + m.ω₂ * x

theorem denom_pos (x : ℝ) : 0 < m.θ + (1 - m.θ) * m.μ.real (Iio x) :=
  add_pos_of_pos_of_nonneg m.θ_pos (mul_nonneg (sub_nonneg.mpr m.θ_lt_one.le) measureReal_nonneg)

theorem measureReal_Iio_pos {x : ℝ} (hx : 0 < x) : 0 < m.μ.real (Iio x) :=
  m.measureReal_pos_of_Ioo le_rfl hx (by simpa using m.δbar_pos) fun _ hz => hz.2

private theorem max_zero_lt {x : ℝ} (hx : (x : EReal) < m.δbar) :
    ((max x 0 : ℝ) : EReal) < m.δbar := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h]
    simpa using m.δbar_pos
  · rwa [max_eq_left h]

theorem measureReal_Ici_pos {x : ℝ} (hx : (x : EReal) < m.δbar) : 0 < m.μ.real (Ici x) :=
  m.measureReal_pos_of_Ioo (le_max_right x 0) (lt_add_one _) (m.max_zero_lt hx)
    fun _ hz => (le_max_left x 0).trans hz.1.le

theorem setIntegral_Ici_pos {x : ℝ} (hx : (x : EReal) < m.δbar) : 0 < ∫ δ in Ici x, δ ∂m.μ :=
  m.setIntegral_id_pos (le_max_right x 0) (lt_add_one _) (m.max_zero_lt hx)
    fun _ hz => (le_max_left x 0).trans hz.1.le

theorem cutoffSaleBad_nonneg (x : ℝ) : 0 ≤ m.cutoffSaleBad x :=
  div_nonneg (m.setIntegral_id_nonneg _) (m.denom_pos x).le

theorem cutoffSaleBad_of_nonpos {x : ℝ} (hx : x ≤ 0) : m.cutoffSaleBad x = 0 := by
  rw [cutoffSaleBad, setIntegral_measure_zero _ (m.measure_Iic_eq_zero hx), zero_div]

theorem cutoffSaleBad_pos {x : ℝ} (hx : 0 < x) : 0 < m.cutoffSaleBad x :=
  div_pos (m.setIntegral_id_pos le_rfl hx (by simpa using m.δbar_pos) (fun _ hz => hz.2.le))
    (m.denom_pos x)

theorem cutoffSaleBad_mono : Monotone m.cutoffSaleBad := by
  intro x y hxy
  by_cases hx : m.μ (Iic x) = 0
  · rw [cutoffSaleBad, setIntegral_measure_zero _ hx, zero_div]
    exact m.cutoffSaleBad_nonneg y
  have hθ := m.θ_pos
  have hθ1 := m.θ_lt_one
  have hFx : 0 < m.μ.real (Iic x) := ENNReal.toReal_pos hx (measure_ne_top _ _)
  have hFxy : m.μ.real (Iic x) ≤ m.μ.real (Iic y) := measureReal_mono (Iic_subset_Iic.mpr hxy)
  have hFy : 0 < m.μ.real (Iic y) := hFx.trans_le hFxy
  have key : ∀ z, 0 < m.μ.real (Iic z) → m.cutoffSaleBad z =
      (∫ δ in Iic z, δ ∂m.μ) / m.μ.real (Iic z) *
        (m.μ.real (Iic z) / (m.θ + (1 - m.θ) * m.μ.real (Iic z))) := by
    intro z hz
    have hd := m.denom_pos z
    rw [m.measureReal_Iio_eq_Iic] at hd
    rw [cutoffSaleBad, m.measureReal_Iio_eq_Iic]
    field_simp
  rw [key x hFx, key y hFy]
  have hmean := MathlibExt.Probability.condMean_Iic_mono hxy (pos_iff_ne_zero.mpr hx)
    (m.integrableOn (Iic y))
  have hdx : 0 < m.θ + (1 - m.θ) * m.μ.real (Iic x) := by nlinarith
  have hdy : 0 < m.θ + (1 - m.θ) * m.μ.real (Iic y) := by nlinarith
  have hfrac : m.μ.real (Iic x) / (m.θ + (1 - m.θ) * m.μ.real (Iic x)) ≤
      m.μ.real (Iic y) / (m.θ + (1 - m.θ) * m.μ.real (Iic y)) := by
    rw [div_le_div_iff₀ hdx hdy]
    nlinarith
  exact mul_le_mul hmean hfrac (div_nonneg hFx.le hdx.le)
    (div_nonneg (m.setIntegral_id_nonneg _) hFy.le)

theorem cutoffGapBad_strictAnti : StrictAnti m.cutoffGapBad := by
  intro x y hxy
  have h1 := m.cutoffSaleBad_mono hxy.le
  have h2 : 0 < (1 - m.θ) * m.ω₁ := mul_pos (sub_pos.mpr m.θ_lt_one) m.ω₁_pos
  simp only [cutoffGapBad]
  nlinarith [m.ω₂_pos]

theorem cutoffGapBad_pos_of_nonpos {x : ℝ} (hx : x ≤ 0) : 0 < m.cutoffGapBad x := by
  rw [cutoffGapBad, m.cutoffSaleBad_of_nonpos hx, mul_zero, sub_zero]
  nlinarith [m.β_pos, m.ω₂_pos]

-- For `Pr(δ̃ ≥ x) > 0`, `E_ns(x) - E_s(x) = E(δ̃ | δ̃ ≥ x) · F(x) / (θ + (1 - θ) F(x))` with
-- `F(x) = Pr(δ̃ < x)`.
theorem cutoffHoldGood_sub_cutoffSaleGood {x : ℝ} (hC : 0 < m.μ.real (Ici x)) :
    m.cutoffHoldGood x - m.cutoffSaleGood x =
      (∫ δ in Ici x, δ ∂m.μ) / m.μ.real (Ici x) *
        (m.μ.real (Iio x) / (m.θ + (1 - m.θ) * m.μ.real (Iio x))) := by
  have hd := m.denom_pos x
  have hC' : m.μ.real (Ici x) = 1 - m.μ.real (Iio x) := by
    linarith [m.measureReal_Iio_add_Ici x]
  rw [hC'] at hC ⊢
  rw [cutoffHoldGood, cutoffSaleGood, hC', div_mul_div_comm, div_sub_div _ _ hC.ne' hd.ne']
  congr 1
  ring

theorem cutoffHoldGood_sub_cutoffSaleGood_mono {x y : ℝ} (hxy : x ≤ y)
    (hy : (y : EReal) < m.δbar) :
    m.cutoffHoldGood x - m.cutoffSaleGood x ≤ m.cutoffHoldGood y - m.cutoffSaleGood y := by
  have hθ := m.θ_pos
  have hθ1 := m.θ_lt_one
  have hCy := m.measureReal_Ici_pos hy
  have hCx : 0 < m.μ.real (Ici x) := hCy.trans_le (measureReal_mono (Ici_subset_Ici.mpr hxy))
  rw [m.cutoffHoldGood_sub_cutoffSaleGood hCx, m.cutoffHoldGood_sub_cutoffSaleGood hCy]
  have hmean := MathlibExt.Probability.condMean_Ici_mono hxy
    (ENNReal.toReal_pos_iff.mp hCy).1 (m.integrableOn (Ici x))
  have hFxy : m.μ.real (Iio x) ≤ m.μ.real (Iio y) := measureReal_mono (Iio_subset_Iio hxy)
  have hFx : 0 ≤ m.μ.real (Iio x) := measureReal_nonneg
  have hdx := m.denom_pos x
  have hdy := m.denom_pos y
  have hfrac : m.μ.real (Iio x) / (m.θ + (1 - m.θ) * m.μ.real (Iio x)) ≤
      m.μ.real (Iio y) / (m.θ + (1 - m.θ) * m.μ.real (Iio y)) := by
    rw [div_le_div_iff₀ hdx hdy]
    nlinarith
  exact mul_le_mul hmean hfrac (div_nonneg hFx hdx.le)
    (div_nonneg (m.setIntegral_id_nonneg _) hCy.le)

theorem cutoffGapGood_lt {x y : ℝ} (hxy : x < y) (hy : (y : EReal) < m.δbar) :
    m.cutoffGapGood x < m.cutoffGapGood y := by
  have h1 := m.cutoffHoldGood_sub_cutoffSaleGood_mono hxy.le hy
  have h2 : 0 < (1 - m.θ) * m.ω₁ := mul_pos (sub_pos.mpr m.θ_lt_one) m.ω₁_pos
  simp only [cutoffGapGood]
  nlinarith [m.ω₂_pos]

theorem cutoffHoldGood_sub_cutoffSaleGood_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    m.cutoffHoldGood x - m.cutoffSaleGood x = 0 := by
  have hF : m.μ.real (Iio x) = 0 := by simp [Measure.real, m.measure_Iio_eq_zero hx]
  have hC : m.μ.real (Ici x) = 1 := by linarith [m.measureReal_Iio_add_Ici x]
  rw [m.cutoffHoldGood_sub_cutoffSaleGood (by rw [hC]; exact one_pos), hF, zero_div, mul_zero]

theorem cutoffGapGood_neg_of_nonpos {x : ℝ} (hx : x ≤ 0) : m.cutoffGapGood x < 0 := by
  rw [cutoffGapGood, m.cutoffHoldGood_sub_cutoffSaleGood_of_nonpos hx, mul_zero, add_zero]
  nlinarith [m.β_pos, m.ω₂_pos]

theorem cutoffHoldGood_sub_cutoffSaleGood_pos {x : ℝ} (hx0 : 0 < x) (hx : (x : EReal) < m.δbar) :
    0 < m.cutoffHoldGood x - m.cutoffSaleGood x := by
  rw [m.cutoffHoldGood_sub_cutoffSaleGood (m.measureReal_Ici_pos hx)]
  exact mul_pos (div_pos (m.setIntegral_Ici_pos hx) (m.measureReal_Ici_pos hx))
    (div_pos (m.measureReal_Iio_pos hx0) (m.denom_pos x))

-- The large shareholder's price impact at a cutoff `x` in the interior of the support is larger
-- in Model G than in Model B.
theorem cutoffSaleBad_lt_cutoffHoldGood_sub_cutoffSaleGood {x : ℝ} (hx0 : 0 < x)
    (hx : (x : EReal) < m.δbar) :
    m.cutoffSaleBad x < m.cutoffHoldGood x - m.cutoffSaleGood x := by
  have hC := m.measureReal_Ici_pos hx
  have hF := m.measureReal_Iio_pos hx0
  have hd := m.denom_pos x
  rw [m.cutoffHoldGood_sub_cutoffSaleGood hC, cutoffSaleBad]
  have hB : ∫ δ in Iic x, δ ∂m.μ = ∫ δ in Iio x, δ ∂m.μ :=
    (setIntegral_congr_set Iio_ae_eq_Iic).symm
  have hBlt : ∫ δ in Iio x, δ ∂m.μ < x * m.μ.real (Iio x) :=
    MathlibExt.Probability.setIntegral_Iio_id_lt_mul (m.integrableOn _)
      (ENNReal.toReal_pos_iff.mp hF).1
  have hA : x * m.μ.real (Ici x) ≤ ∫ δ in Ici x, δ ∂m.μ :=
    setIntegral_ge_of_const_le_real measurableSet_Ici (measure_ne_top _ _) (fun _ hx => hx)
      (m.integrableOn _)
  have h1 : (∫ δ in Iio x, δ ∂m.μ) * m.μ.real (Ici x) <
      (∫ δ in Ici x, δ ∂m.μ) * m.μ.real (Iio x) := by
    nlinarith [mul_lt_mul_of_pos_right hBlt hC, mul_le_mul_of_nonneg_right hA hF.le]
  rw [hB, div_mul_div_comm, div_lt_div_iff₀ hd (mul_pos hC hd)]
  nlinarith [mul_lt_mul_of_pos_right h1 hd]

/-! ### Equilibria with a cutoff below `δ̄` -/

theorem expectSale_bad {x : ℝ} {sell : Bool → Bool} (h1 : sell true = true)
    (h0 : sell false = false) : m.expectSale (Iic x) sell = m.cutoffSaleBad x := by
  have hp := m.measureReal_compl_Iic x
  simp only [expectSale, saleMass, saleProb, actionProb, actionGain, h1, h0, ite_true,
    Bool.false_eq_true, ite_false]
  rw [cutoffSaleBad, m.measureReal_Iio_eq_Iic, hp]
  congr 1 <;> ring

theorem expectHold_bad {x : ℝ} {sell : Bool → Bool} (h1 : sell true = true) :
    m.expectHold (Iic x) sell = 0 := by
  simp [expectHold, saleProb, h1]

theorem cutoff_bad {x : ℝ} {sell : Bool → Bool} (h1 : sell true = true)
    (h0 : sell false = false) :
    m.cutoff (Iic x) sell = (m.β - (1 - m.θ) * m.ω₁ * m.cutoffSaleBad x) / m.ω₂ := by
  rw [cutoff, m.expectSale_bad h1 h0, m.expectHold_bad h1]
  simp only [saleProb, h1, h0, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem expectSale_good {x : ℝ} {sell : Bool → Bool} (h1 : sell true = false)
    (h0 : sell false = true) : m.expectSale (Ici x) sell = m.cutoffSaleGood x := by
  have hp := m.measureReal_compl_Ici x
  have hF : m.μ.real (Iio x) = 1 - m.μ.real (Ici x) := by
    linarith [m.measureReal_Iio_add_Ici x]
  simp only [expectSale, saleMass, saleProb, actionProb, actionGain, h1, h0, ite_true,
    Bool.false_eq_true, ite_false]
  rw [cutoffSaleGood, hF, hp]
  congr 1
  ring

theorem expectHold_good {x : ℝ} {sell : Bool → Bool} (h1 : sell true = false)
    (h0 : sell false = true) : m.expectHold (Ici x) sell = m.cutoffHoldGood x := by
  have hθ : 1 - m.θ ≠ 0 := (sub_pos.mpr m.θ_lt_one).ne'
  simp only [expectHold, holdMass, saleProb, actionProb, actionGain, h1, h0, ite_true,
    Bool.false_eq_true, ite_false, sub_self, zero_mul, add_zero]
  rw [cutoffHoldGood, mul_div_mul_left _ _ hθ]

theorem cutoff_good {x : ℝ} {sell : Bool → Bool} (h1 : sell true = false)
    (h0 : sell false = true) :
    m.cutoff (Ici x) sell =
      (m.β - (1 - m.θ) * m.ω₁ * (m.cutoffHoldGood x - m.cutoffSaleGood x)) / m.ω₂ := by
  rw [cutoff, m.expectSale_good h1 h0, m.expectHold_good h1 h0]
  simp only [saleProb, h1, h0, ite_true, Bool.false_eq_true, ite_false]
  ring

-- An equilibrium of Model B with a cutoff `x < δ̄` has `0 < x`, and the large shareholder sells
-- exactly when the manager acts.
theorem isEquilibrium_bad_Iic {x : ℝ} {sell : Bool → Bool} (hx : (x : EReal) < m.δbar)
    (h : m.IsEquilibrium .bad (Iic x) sell) :
    0 < x ∧ sell true = true ∧ sell false = false := by
  have hcut : x = m.cutoff (Iic x) sell := Iic_inj.mp (m.eq_Iic_of_isEquilibrium h)
  have hT := (h.2 true).trans (m.valueOn_le_iff .bad (Iic x) sell true)
  have hF := (h.2 false).trans (m.valueOn_le_iff .bad (Iic x) sell false)
  simp only [actionGain, actionProb, AgencyProblem.sign] at hT hF
  have hx0 : 0 < x := by
    refine not_le.mp fun hle => ?_
    have hp : m.μ.real (Iic x) = 0 := by simp [Measure.real, m.measure_Iic_eq_zero hle]
    have hG : ∫ δ in Iic x, δ ∂m.μ = 0 := setIntegral_measure_zero _ (m.measure_Iic_eq_zero hle)
    have h1 : sell true = true := hT.mpr (by rw [hp, hG]; simp)
    have hEs : m.expectSale (Iic x) sell = 0 := by simp [expectSale, actionGain, hG]
    have h0 : sell false = true := hF.mpr (by rw [hEs]; simp)
    have hc : m.cutoff (Iic x) sell = m.β / m.ω₂ := by simp [cutoff, saleProb, h1, h0]
    linarith [hcut.trans hc, div_pos m.β_pos m.ω₂_pos]
  refine ⟨hx0, ?_⟩
  have hδ : ((0 : ℝ) : EReal) < m.δbar := by simpa using m.δbar_pos
  have hp : 0 < m.μ.real (Iic x) := m.measureReal_pos_of_Ioo le_rfl hx0 hδ (fun _ hz => hz.2.le)
  have hr : 0 < m.μ.real (Iic x)ᶜ := m.measureReal_pos_of_Ioo hx0.le (lt_add_one x) hx
    (by rw [compl_Iic]; exact Ioo_subset_Ioi_self)
  have hG : 0 < ∫ δ in Iic x, δ ∂m.μ := m.setIntegral_id_pos le_rfl hx0 hδ (fun _ hz => hz.2.le)
  have hpr : m.μ.real (Iic x)ᶜ = 1 - m.μ.real (Iic x) := m.measureReal_compl_Iic x
  have hS : 0 < m.saleMass (Iic x) sell := by
    have := m.saleProb_pos sell true
    have := m.saleProb_pos sell false
    simp only [saleMass, actionProb]
    positivity
  have hEs : 0 < m.expectSale (Iic x) sell :=
    div_pos (mul_pos (m.saleProb_pos _ _) hG) hS
  have h0 : sell false = false := by
    by_contra hne
    have := hF.mp (by simpa using hne)
    nlinarith [mul_pos hEs hr]
  refine ⟨?_, h0⟩
  by_contra hne
  have h1 : sell true = false := by simpa using hne
  have hE : m.expectSale (Iic x) sell = ∫ δ in Iic x, δ ∂m.μ := by
    have hθ := m.θ_pos
    simp only [expectSale, saleMass, saleProb, actionProb, actionGain, h1, h0,
      Bool.false_eq_true, ite_false]
    rw [hpr]
    field_simp
    ring
  have hnot := hT.not.mp (by simp [h1])
  rw [hE] at hnot
  nlinarith [measureReal_le_one (μ := m.μ) (s := Iic x)]

-- An equilibrium of Model G with a cutoff `x < δ̄` has `0 < x`, and the large shareholder sells
-- exactly when the manager does not act.
theorem isEquilibrium_good_Ici {x : ℝ} {sell : Bool → Bool} (hx : (x : EReal) < m.δbar)
    (h : m.IsEquilibrium .good (Ici x) sell) :
    0 < x ∧ sell true = false ∧ sell false = true := by
  have hcut : x = m.cutoff (Ici x) sell := Ici_inj.mp (m.eq_Ici_of_isEquilibrium h)
  have hT := (h.2 true).trans (m.valueOn_le_iff .good (Ici x) sell true)
  have hF := (h.2 false).trans (m.valueOn_le_iff .good (Ici x) sell false)
  simp only [actionGain, actionProb, AgencyProblem.sign, one_mul] at hT hF
  have hpr : m.μ.real (Ici x)ᶜ = 1 - m.μ.real (Ici x) := m.measureReal_compl_Ici x
  have hEs0 : 0 ≤ m.expectSale (Ici x) sell := by
    have := m.saleProb_pos sell true
    have := m.saleProb_pos sell false
    simp only [expectSale, saleMass, actionProb, actionGain]
    have : 0 ≤ m.μ.real (Ici x)ᶜ := measureReal_nonneg
    have : 0 ≤ ∫ δ in Ici x, δ ∂m.μ := m.setIntegral_id_nonneg _
    positivity
  have h0 : sell false = true := hF.mpr (mul_nonneg hEs0 measureReal_nonneg)
  have hx0 : 0 < x := by
    refine not_le.mp fun hle => ?_
    have hr : m.μ.real (Ici x)ᶜ = 0 := by
      rw [compl_Ici]
      simp [Measure.real, m.measure_Iio_eq_zero hle]
    have hp : m.μ.real (Ici x) = 1 := by linarith
    have hE : m.expectSale (Ici x) sell = ∫ δ in Ici x, δ ∂m.μ := by
      have := (m.saleProb_pos sell true).ne'
      simp only [expectSale, saleMass, actionProb, actionGain, hp, hr, mul_one, mul_zero, add_zero]
      field_simp
    have h1 : sell true = true := hT.mpr (by rw [hE, hp, mul_one])
    have hc : m.cutoff (Ici x) sell = m.β / m.ω₂ := by simp [cutoff, saleProb, h1, h0]
    linarith [hcut.trans hc, div_pos m.β_pos m.ω₂_pos]
  refine ⟨hx0, ?_, h0⟩
  have hp : 0 < m.μ.real (Ici x) := m.measureReal_Ici_pos hx
  have hr : 0 < m.μ.real (Ici x)ᶜ := by
    rw [compl_Ici]
    exact m.measureReal_Iio_pos hx0
  have hA : 0 < ∫ δ in Ici x, δ ∂m.μ := m.setIntegral_Ici_pos hx
  by_contra hne
  have h1 : sell true = true := by simpa using hne
  have hE : m.expectSale (Ici x) sell = ∫ δ in Ici x, δ ∂m.μ := by
    simp only [expectSale, saleMass, saleProb, actionProb, actionGain, h1, h0, ite_true, one_mul]
    rw [hpr]
    simp
  have := hT.mp h1
  rw [hE] at this
  nlinarith

-- A solution `x < δ̄` of the cutoff equation of Model B is an equilibrium cutoff, with the large
-- shareholder selling exactly when the manager acts.
theorem isEquilibrium_bad_of_cutoffGap {x : ℝ} (hx : (x : EReal) < m.δbar)
    (hgap : m.cutoffGapBad x = 0) : m.IsEquilibrium .bad (Iic x) (fun d => d) := by
  have hx0 : 0 < x :=
    not_le.mp fun hle => by linarith [m.cutoffGapBad_pos_of_nonpos hle]
  have h1 : (fun d : Bool => d) true = true := rfl
  have h0 : (fun d : Bool => d) false = false := rfl
  have hθ := m.θ_pos
  have hθ1 := m.θ_lt_one
  have hδ : ((0 : ℝ) : EReal) < m.δbar := by simpa using m.δbar_pos
  have hp : 0 < m.μ.real (Iic x) := m.measureReal_pos_of_Ioo le_rfl hx0 hδ (fun _ hz => hz.2.le)
  have hr : 0 < m.μ.real (Iic x)ᶜ := m.measureReal_pos_of_Ioo hx0.le (lt_add_one x) hx
    (by rw [compl_Iic]; exact Ioo_subset_Ioi_self)
  have hG : 0 < ∫ δ in Iic x, δ ∂m.μ := m.setIntegral_id_pos le_rfl hx0 hδ (fun _ hz => hz.2.le)
  have hd := m.denom_pos x
  refine ⟨fun δ => ?_, fun d => ?_⟩
  · rw [m.payoff_le_iff_bad, m.cutoff_bad h1 h0, mem_Iic]
    have : (m.β - (1 - m.θ) * m.ω₁ * m.cutoffSaleBad x) / m.ω₂ = x := by
      rw [div_eq_iff m.ω₂_pos.ne']
      simp only [cutoffGapBad] at hgap
      linarith
    rw [this]
  · rw [m.valueOn_le_iff, m.expectSale_bad h1 h0]
    have hEs := m.cutoffSaleBad_pos hx0
    cases d
    · simp only [actionGain, actionProb, AgencyProblem.sign, Bool.false_eq_true, false_iff,
        not_le]
      nlinarith [mul_pos hEs hr]
    · simp only [actionGain, actionProb, AgencyProblem.sign, true_iff]
      have hd' : 0 < m.θ + (1 - m.θ) * m.μ.real (Iic x) := by
        rw [← m.measureReal_Iio_eq_Iic]
        exact hd
      have hle : m.cutoffSaleBad x * m.μ.real (Iic x) ≤ ∫ δ in Iic x, δ ∂m.μ := by
        rw [cutoffSaleBad, m.measureReal_Iio_eq_Iic, div_mul_eq_mul_div, div_le_iff₀ hd']
        nlinarith [mul_nonneg (mul_nonneg hG.le hθ.le)
          (sub_nonneg.mpr (measureReal_le_one (μ := m.μ) (s := Iic x)))]
      linarith

-- A solution `x < δ̄` of the cutoff equation of Model G is an equilibrium cutoff, with the large
-- shareholder selling exactly when the manager does not act.
theorem isEquilibrium_good_of_cutoffGap {x : ℝ} (hx : (x : EReal) < m.δbar)
    (hgap : m.cutoffGapGood x = 0) : m.IsEquilibrium .good (Ici x) (fun d => !d) := by
  have hx0 : 0 < x :=
    not_le.mp fun hle => by linarith [m.cutoffGapGood_neg_of_nonpos hle]
  have h1 : (fun d : Bool => !d) true = false := rfl
  have h0 : (fun d : Bool => !d) false = true := rfl
  have hθ := m.θ_pos
  have hθ1 := m.θ_lt_one
  have hp : 0 < m.μ.real (Ici x) := m.measureReal_Ici_pos hx
  have hF := m.measureReal_Iio_pos hx0
  have hA : 0 < ∫ δ in Ici x, δ ∂m.μ := m.setIntegral_Ici_pos hx
  have hd := m.denom_pos x
  have hsum := m.measureReal_Iio_add_Ici x
  refine ⟨fun δ => ?_, fun d => ?_⟩
  · rw [m.payoff_le_iff_good, m.cutoff_good h1 h0, mem_Ici]
    have : (m.β - (1 - m.θ) * m.ω₁ * (m.cutoffHoldGood x - m.cutoffSaleGood x)) / m.ω₂ = x := by
      rw [div_eq_iff m.ω₂_pos.ne']
      simp only [cutoffGapGood] at hgap
      linarith
    rw [this]
  · rw [m.valueOn_le_iff, m.expectSale_good h1 h0]
    cases d
    · simp only [actionGain, actionProb, AgencyProblem.sign, Bool.not_false, true_iff, one_mul,
        mul_zero]
      have : 0 ≤ m.cutoffSaleGood x :=
        div_nonneg (mul_nonneg hθ.le hA.le) hd.le
      exact mul_nonneg this measureReal_nonneg
    · simp only [actionGain, actionProb, AgencyProblem.sign, Bool.not_true, Bool.false_eq_true,
        false_iff, not_le, one_mul]
      have hC : m.μ.real (Ici x) = 1 - m.μ.real (Iio x) := by linarith
      rw [cutoffSaleGood, div_mul_eq_mul_div, div_lt_iff₀ hd, hC]
      nlinarith [mul_pos hA hF]

/-- **Interior cutoffs of the exit model under action monitoring.** In the exit model `m`, with
action-only monitoring and `θ ∈ (0, 1)`, write `F(x) = Pr(δ̃ < x)`, `E(δ̃; A)` for the
expectation of `δ̃` on an event `A`,
`E_s^B(x) = E(δ̃; δ̃ ≤ x) / (θ + (1 - θ) F(x))`, `E_s^G(x) = θ E(δ̃; δ̃ ≥ x) / (θ + (1 - θ) F(x))`
and `E_ns^G(x) = E(δ̃ | δ̃ ≥ x)`.
* Model B: in every equilibrium in which the manager acts exactly when `δ̃ ≤ x`, with `x < δ̄`,
  the large shareholder sells if the action is taken, the market's expectations of `ã δ̃` after
  a sale and after no sale are `E_s^B(x)` and `0`, `β - (1 - θ) ω₁ E_s^B(x) - ω₂ x = 0`,
  `x < β / ω₂`, and the equilibrium is disciplining. The equation has at most one real
  solution.
* Model G: in every equilibrium in which the manager acts exactly when `δ̃ ≥ x`, with `x < δ̄`,
  the large shareholder sells if the action is not taken, the market's expectations of `ã δ̃`
  after a sale and after no sale are `E_s^G(x)` and `E_ns^G(x)`,
  `-β + (1 - θ) ω₁ (E_ns^G(x) - E_s^G(x)) + ω₂ x = 0`, and `x < β / ω₂`. The equation has at
  most one solution below `δ̄`.
* If `x_B` solves the equation of Model B and `x_G < δ̄` solves that of Model G, then
  `x_G < x_B`.

Admati and Pfleiderer state the uniqueness for equilibria and the comparison for equilibrium
cutoffs.

Source: A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering
of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read): Section 2,
equations (4), (5), (9), (10) and Proposition 1 (i), (ii), (iv), with its proof in the
appendix. -/
theorem interior_cutoffs :
    (∀ (x : ℝ) (sell : Bool → Bool), (x : EReal) < m.δbar → m.IsEquilibrium .bad (Iic x) sell →
      sell true = true ∧ m.expectSale (Iic x) sell = m.cutoffSaleBad x ∧
        m.expectHold (Iic x) sell = 0 ∧ m.cutoffGapBad x = 0 ∧ x < m.β / m.ω₂ ∧
        m.IsDisciplining .bad (Iic x)) ∧
    (∀ x y : ℝ, m.cutoffGapBad x = 0 → m.cutoffGapBad y = 0 → x = y) ∧
    (∀ (x : ℝ) (sell : Bool → Bool), (x : EReal) < m.δbar → m.IsEquilibrium .good (Ici x) sell →
      sell false = true ∧ m.expectSale (Ici x) sell = m.cutoffSaleGood x ∧
        m.expectHold (Ici x) sell = m.cutoffHoldGood x ∧ m.cutoffGapGood x = 0 ∧
        x < m.β / m.ω₂) ∧
    (∀ x y : ℝ, (x : EReal) < m.δbar → (y : EReal) < m.δbar →
      m.cutoffGapGood x = 0 → m.cutoffGapGood y = 0 → x = y) ∧
    (∀ xB xG : ℝ, (xG : EReal) < m.δbar → m.cutoffGapBad xB = 0 → m.cutoffGapGood xG = 0 →
      xG < xB) := by
  have hc : 0 < (1 - m.θ) * m.ω₁ := mul_pos (sub_pos.mpr m.θ_lt_one) m.ω₁_pos
  refine ⟨fun x sell hx h => ?_, fun x y hx hy => m.cutoffGapBad_strictAnti.injective
    (hx.trans hy.symm), fun x sell hx h => ?_, fun x y hxδ hyδ hx hy => ?_,
    fun xB xG hG hgB hgG => ?_⟩
  · obtain ⟨hx0, h1, h0⟩ := m.isEquilibrium_bad_Iic hx h
    have hcut : x = m.cutoff (Iic x) sell := Iic_inj.mp (m.eq_Iic_of_isEquilibrium h)
    rw [m.cutoff_bad h1 h0, eq_div_iff m.ω₂_pos.ne'] at hcut
    have hgap : m.cutoffGapBad x = 0 := by
      simp only [cutoffGapBad]
      linarith
    have hlt : x < m.β / m.ω₂ := by
      rw [lt_div_iff₀ m.ω₂_pos]
      nlinarith [m.cutoffSaleBad_pos hx0]
    refine ⟨h1, m.expectSale_bad h1 h0, m.expectHold_bad h1, hgap, hlt, ?_⟩
    rw [isDisciplining_bad_iff]
    have hsplit : Iic (m.β / m.ω₂) = Iic x ∪ Ioc x (m.β / m.ω₂) :=
      (Iic_union_Ioc_eq_Iic hlt.le).symm
    have hdisj : Disjoint (Iic x) (Ioc x (m.β / m.ω₂)) :=
      Set.disjoint_left.mpr fun z hz hz' => (not_le.mpr hz'.1) hz
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc (m.integrableOn _) (m.integrableOn _)]
    have := m.setIntegral_id_pos hx0.le hlt (lt_trans (EReal.coe_lt_coe_iff.mpr hlt) m.cutoff_lt)
      (Ioo_subset_Ioc_self : Ioo x (m.β / m.ω₂) ⊆ Ioc x (m.β / m.ω₂))
    linarith
  · obtain ⟨hx0, h1, h0⟩ := m.isEquilibrium_good_Ici hx h
    have hcut : x = m.cutoff (Ici x) sell := Ici_inj.mp (m.eq_Ici_of_isEquilibrium h)
    rw [m.cutoff_good h1 h0, eq_div_iff m.ω₂_pos.ne'] at hcut
    have hgap : m.cutoffGapGood x = 0 := by
      simp only [cutoffGapGood]
      linarith
    have hlt : x < m.β / m.ω₂ := by
      rw [lt_div_iff₀ m.ω₂_pos]
      nlinarith [m.cutoffHoldGood_sub_cutoffSaleGood_pos hx0 hx]
    exact ⟨h0, m.expectSale_good h1 h0, m.expectHold_good h1 h0, hgap, hlt⟩
  · rcases lt_trichotomy x y with hxy | hxy | hxy
    · linarith [m.cutoffGapGood_lt hxy hyδ]
    · exact hxy
    · linarith [m.cutoffGapGood_lt hxy hxδ]
  · have hB0 : 0 < xB :=
      not_le.mp fun hle => by linarith [m.cutoffGapBad_pos_of_nonpos hle]
    have hB : (xB : EReal) < m.δbar := by
      refine lt_trans (EReal.coe_lt_coe_iff.mpr ?_) m.cutoff_lt
      rw [lt_div_iff₀ m.ω₂_pos]
      simp only [cutoffGapBad] at hgB
      nlinarith [m.cutoffSaleBad_pos hB0]
    have hpos : 0 < m.cutoffGapGood xB := by
      have := m.cutoffSaleBad_lt_cutoffHoldGood_sub_cutoffSaleGood hB0 hB
      simp only [cutoffGapGood]
      simp only [cutoffGapBad] at hgB
      nlinarith
    refine not_le.mp fun hle => ?_
    rcases hle.lt_or_eq with hlt | heq
    · linarith [m.cutoffGapGood_lt hlt hG]
    · rw [heq] at hpos
      linarith

-- In Model G, an equilibrium cutoff `x < β / ω₂` with `0 ≤ x` is disciplining.
theorem isDisciplining_good_Ici {x : ℝ} (hx0 : 0 ≤ x) (hlt : x < m.β / m.ω₂) :
    m.IsDisciplining .good (Ici x) := by
  rw [isDisciplining_good_iff, compl_Ici]
  have hsplit : Iio (m.β / m.ω₂) = Iio x ∪ Ico x (m.β / m.ω₂) :=
    (Iio_union_Ico_eq_Iio hlt.le).symm
  have hdisj : Disjoint (Iio x) (Ico x (m.β / m.ω₂)) :=
    Set.disjoint_left.mpr fun z hz hz' => (not_le.mpr hz) hz'.1
  rw [hsplit, setIntegral_union hdisj measurableSet_Ico (m.integrableOn _) (m.integrableOn _)]
  have := m.setIntegral_id_pos hx0 hlt (lt_trans (EReal.coe_lt_coe_iff.mpr hlt) m.cutoff_lt)
    (Ioo_subset_Ico_self : Ioo x (m.β / m.ω₂) ⊆ Ico x (m.β / m.ω₂))
  linarith

/-! ### Every equilibrium -/

-- In Model B every equilibrium has a cutoff below `δ̄`.
theorem cutoff_lt_δbar_of_isEquilibrium_bad {act : Set ℝ} {sell : Bool → Bool}
    (h : m.IsEquilibrium .bad act sell) : ((m.cutoff act sell : ℝ) : EReal) < m.δbar := by
  obtain ⟨c, hc⟩ : ∃ c, m.cutoff act sell = c := ⟨_, rfl⟩
  have hact : act = Iic c := by
    rw [← hc]
    exact m.eq_Iic_of_isEquilibrium h
  subst hact
  rw [hc]
  refine not_le.mp fun hle => ?_
  have hnull : m.μ (Iic c)ᶜ = 0 := by
    rw [compl_Iic]
    refine measure_mono_null (show Ioi c ⊆ m.μ.supportᶜ from fun x hx hsupp => ?_)
      Measure.measure_compl_support
    rw [m.support_eq] at hsupp
    exact (not_lt.mpr (EReal.coe_le_coe_iff.mp (hsupp.2.trans hle))) hx
  have h0 : m.μ.real (Iic c)ᶜ = 0 := by rw [Measure.real, hnull, ENNReal.toReal_zero]
  have h1 : m.μ.real (Iic c) = 1 := by linarith [m.measureReal_compl_Iic c]
  have hT := (h.2 true).trans (m.valueOn_le_iff .bad (Iic c) sell true)
  have hF := (h.2 false).trans (m.valueOn_le_iff .bad (Iic c) sell false)
  simp only [actionGain, actionProb, AgencyProblem.sign, h0, h1] at hT hF
  have hs0 : sell false = true := hF.mpr (by simp)
  have hq := (m.saleProb_pos sell true).ne'
  have hEs : m.expectSale (Iic c) sell = ∫ δ in Iic c, δ ∂m.μ := by
    simp only [expectSale, saleMass, actionProb, actionGain, h0, h1, mul_one, mul_zero, add_zero]
    field_simp
  have hs1 : sell true = true := hT.mpr (by rw [hEs]; simp)
  have hcut : m.cutoff (Iic c) sell = m.β / m.ω₂ := by simp [cutoff, saleProb, hs1, hs0]
  have hlt := m.cutoff_lt
  rw [← hcut, hc] at hlt
  exact absurd hle (not_le.mpr hlt)

-- In Model G every equilibrium has a cutoff below `δ̄`.
theorem cutoff_lt_δbar_of_isEquilibrium_good {act : Set ℝ} {sell : Bool → Bool}
    (h : m.IsEquilibrium .good act sell) : ((m.cutoff act sell : ℝ) : EReal) < m.δbar := by
  obtain ⟨c, hc⟩ : ∃ c, m.cutoff act sell = c := ⟨_, rfl⟩
  have hact : act = Ici c := by
    rw [← hc]
    exact m.eq_Ici_of_isEquilibrium h
  subst hact
  rw [hc]
  refine not_le.mp fun hle => ?_
  have hnull : m.μ (Ici c) = 0 := by
    rw [← measure_congr (Ioi_ae_eq_Ici (μ := m.μ))]
    refine measure_mono_null (show Ioi c ⊆ m.μ.supportᶜ from fun x hx hsupp => ?_)
      Measure.measure_compl_support
    rw [m.support_eq] at hsupp
    exact (not_lt.mpr (EReal.coe_le_coe_iff.mp (hsupp.2.trans hle))) hx
  have h1 : m.μ.real (Ici c) = 0 := by simp [Measure.real, hnull]
  have h0 : m.μ.real (Ici c)ᶜ = 1 := by linarith [m.measureReal_compl_Ici c]
  have hG : ∫ δ in Ici c, δ ∂m.μ = 0 := setIntegral_measure_zero _ hnull
  have hT := (h.2 true).trans (m.valueOn_le_iff .good (Ici c) sell true)
  have hF := (h.2 false).trans (m.valueOn_le_iff .good (Ici c) sell false)
  simp only [actionGain, actionProb, AgencyProblem.sign, h0, h1, hG] at hT hF
  have hs1 : sell true = true := hT.mpr (by simp)
  have hEs : m.expectSale (Ici c) sell = 0 := by simp [expectSale, actionGain, hG]
  have hs0 : sell false = true := hF.mpr (by rw [hEs]; simp)
  have hcut : m.cutoff (Ici c) sell = m.β / m.ω₂ := by simp [cutoff, saleProb, hs1, hs0]
  have hlt := m.cutoff_lt
  rw [← hcut, hc] at hlt
  exact absurd hle (not_le.mpr hlt)

-- Model B has at most one equilibrium.
theorem isEquilibrium_bad_unique {act₁ act₂ : Set ℝ} {sell₁ sell₂ : Bool → Bool}
    (h₁ : m.IsEquilibrium .bad act₁ sell₁) (h₂ : m.IsEquilibrium .bad act₂ sell₂) :
    act₁ = act₂ ∧ sell₁ = sell₂ := by
  have hδ₁ := m.cutoff_lt_δbar_of_isEquilibrium_bad h₁
  have hδ₂ := m.cutoff_lt_δbar_of_isEquilibrium_bad h₂
  have hact₁ := m.eq_Iic_of_isEquilibrium h₁
  have hact₂ := m.eq_Iic_of_isEquilibrium h₂
  rw [hact₁] at h₁
  rw [hact₂] at h₂
  obtain ⟨hx₁, s₁t, s₁f⟩ := m.isEquilibrium_bad_Iic hδ₁ h₁
  obtain ⟨hx₂, s₂t, s₂f⟩ := m.isEquilibrium_bad_Iic hδ₂ h₂
  have hg₁ := (m.interior_cutoffs.1 _ _ hδ₁ h₁).2.2.2.1
  have hg₂ := (m.interior_cutoffs.1 _ _ hδ₂ h₂).2.2.2.1
  refine ⟨by rw [hact₁, hact₂, m.interior_cutoffs.2.1 _ _ hg₁ hg₂], funext fun d => ?_⟩
  cases d <;> simp [s₁t, s₁f, s₂t, s₂f]

-- Model G has at most one equilibrium.
theorem isEquilibrium_good_unique {act₁ act₂ : Set ℝ} {sell₁ sell₂ : Bool → Bool}
    (h₁ : m.IsEquilibrium .good act₁ sell₁) (h₂ : m.IsEquilibrium .good act₂ sell₂) :
    act₁ = act₂ ∧ sell₁ = sell₂ := by
  have hδ₁ := m.cutoff_lt_δbar_of_isEquilibrium_good h₁
  have hδ₂ := m.cutoff_lt_δbar_of_isEquilibrium_good h₂
  have hact₁ := m.eq_Ici_of_isEquilibrium h₁
  have hact₂ := m.eq_Ici_of_isEquilibrium h₂
  rw [hact₁] at h₁
  rw [hact₂] at h₂
  obtain ⟨hx₁, s₁t, s₁f⟩ := m.isEquilibrium_good_Ici hδ₁ h₁
  obtain ⟨hx₂, s₂t, s₂f⟩ := m.isEquilibrium_good_Ici hδ₂ h₂
  have hg₁ := (m.interior_cutoffs.2.2.1 _ _ hδ₁ h₁).2.2.2.1
  have hg₂ := (m.interior_cutoffs.2.2.1 _ _ hδ₂ h₂).2.2.2.1
  refine ⟨by rw [hact₁, hact₂, m.interior_cutoffs.2.2.2.1 _ _ hδ₁ hδ₂ hg₁ hg₂],
    funext fun d => ?_⟩
  cases d <;> simp [s₁t, s₁f, s₂t, s₂f]

-- Every equilibrium of Model B is disciplining.
theorem isDisciplining_of_isEquilibrium_bad {act : Set ℝ} {sell : Bool → Bool}
    (h : m.IsEquilibrium .bad act sell) : m.IsDisciplining .bad act := by
  have hδ := m.cutoff_lt_δbar_of_isEquilibrium_bad h
  have hact := m.eq_Iic_of_isEquilibrium h
  rw [hact] at h ⊢
  exact (m.interior_cutoffs.1 _ _ hδ h).2.2.2.2.2

-- Every equilibrium of Model G is disciplining.
theorem isDisciplining_of_isEquilibrium_good {act : Set ℝ} {sell : Bool → Bool}
    (h : m.IsEquilibrium .good act sell) : m.IsDisciplining .good act := by
  have hδ := m.cutoff_lt_δbar_of_isEquilibrium_good h
  have hact := m.eq_Ici_of_isEquilibrium h
  rw [hact] at h ⊢
  exact m.isDisciplining_good_Ici (m.isEquilibrium_good_Ici hδ h).1.le
    (m.interior_cutoffs.2.2.1 _ _ hδ h).2.2.2.2

/-- **The exit model has at most one equilibrium, which is disciplining.** In the exit model `m`,
with action-only monitoring and the conventions of `ExitModel.IsEquilibrium` for events of
probability zero:
* in Model B, every equilibrium has a cutoff `x` with `0 < x < β / ω₂`, so that `x < δ̄`: the
  manager acts exactly when `δ̃ ≤ x`, and when not forced to sell the large shareholder sells
  exactly when he acts; it is the only equilibrium, and it is disciplining;
* in Model G, every equilibrium has a cutoff `x` with `0 < x < β / ω₂`: the manager acts exactly
  when `δ̃ ≥ x`, and when not forced to sell the large shareholder sells exactly when he does not
  act; it is the only equilibrium, and it is disciplining.

Admati and Pfleiderer's Proposition 1 states that in both models there exists a unique
equilibrium, that it is characterized by such a cutoff below `β / ω₂`, and that it is
disciplining; existence is not stated here. The theorem holds under the conventions of
`ExitModel.IsEquilibrium` for events of probability zero, which are a correction of the source
(see `ExitModel.IsEquilibrium`).

Source: A. R. Admati and P. Pfleiderer, *Rev. Financ. Stud.* 22(7) (2009) 2645–2685, numbering
of the July 2007 Stanford GSB Research Paper No. 1918(R2) (the version read): Section 2,
Proposition 1 (i) and (ii), with its proof in the appendix. -/
theorem isEquilibrium_unique_disciplining :
    (∀ (act : Set ℝ) (sell : Bool → Bool), m.IsEquilibrium .bad act sell →
      ∃ x : ℝ, 0 < x ∧ x < m.β / m.ω₂ ∧ act = Iic x ∧ sell = (fun d => d) ∧
        m.IsDisciplining .bad act ∧
        ∀ (act' : Set ℝ) (sell' : Bool → Bool), m.IsEquilibrium .bad act' sell' →
          act' = act ∧ sell' = sell) ∧
    ∀ (act : Set ℝ) (sell : Bool → Bool), m.IsEquilibrium .good act sell →
      ∃ x : ℝ, 0 < x ∧ x < m.β / m.ω₂ ∧ act = Ici x ∧ sell = (fun d => !d) ∧
        m.IsDisciplining .good act ∧
        ∀ (act' : Set ℝ) (sell' : Bool → Bool), m.IsEquilibrium .good act' sell' →
          act' = act ∧ sell' = sell := by
  refine ⟨fun act sell h => ?_, fun act sell h => ?_⟩
  · have hδ := m.cutoff_lt_δbar_of_isEquilibrium_bad h
    have hact := m.eq_Iic_of_isEquilibrium h
    have hdisc := m.isDisciplining_of_isEquilibrium_bad h
    have huniq : ∀ (act' : Set ℝ) (sell' : Bool → Bool), m.IsEquilibrium .bad act' sell' →
        act' = act ∧ sell' = sell := fun _ _ h' => m.isEquilibrium_bad_unique h' h
    rw [hact] at h
    obtain ⟨hx0, h1, h0⟩ := m.isEquilibrium_bad_Iic hδ h
    refine ⟨_, hx0, (m.interior_cutoffs.1 _ _ hδ h).2.2.2.2.1, hact, funext fun d => ?_, hdisc,
      huniq⟩
    cases d <;> simp [h1, h0]
  · have hδ := m.cutoff_lt_δbar_of_isEquilibrium_good h
    have hact := m.eq_Ici_of_isEquilibrium h
    have hdisc := m.isDisciplining_of_isEquilibrium_good h
    have huniq : ∀ (act' : Set ℝ) (sell' : Bool → Bool), m.IsEquilibrium .good act' sell' →
        act' = act ∧ sell' = sell := fun _ _ h' => m.isEquilibrium_good_unique h' h
    rw [hact] at h
    obtain ⟨hx0, h1, h0⟩ := m.isEquilibrium_good_Ici hδ h
    refine ⟨_, hx0, (m.interior_cutoffs.2.2.1 _ _ hδ h).2.2.2.2, hact, funext fun d => ?_, hdisc,
      huniq⟩
    cases d <;> simp [h1, h0]

end ExitModel

end Domains.Economics.Finance
