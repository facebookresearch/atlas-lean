/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace WantedExt.Economics.MarriageMarketWithNoisySignals

noncomputable section

def cumulativeDensity (lower : ℝ) (d : ℝ → ℝ → ℝ) (s x : ℝ) : ℝ :=
  ∫ r in Icc lower s, d r x

/-- A population's types and the signals it generates for its potential partners. -/
structure Population where
  typeLower : ℝ
  typeUpper : ℝ
  signalLower : ℝ
  signalUpper : ℝ
  type_pos : 0 < typeLower
  type_lt : typeLower < typeUpper
  signal_lt : signalLower < signalUpper
  density : ℝ → ℝ
  signalDensity : ℝ → ℝ → ℝ
  density_continuous : ContinuousOn density (Icc typeLower typeUpper)
  density_pos : ∀ x ∈ Icc typeLower typeUpper, 0 < density x
  density_integral : ∫ x in Icc typeLower typeUpper, density x = 1
  signal_continuous : ContinuousOn (fun z : ℝ × ℝ => signalDensity z.1 z.2)
    ((Icc signalLower signalUpper) ×ˢ (Icc typeLower typeUpper))
  signal_pos : ∀ s ∈ Icc signalLower signalUpper,
    ∀ x ∈ Icc typeLower typeUpper, 0 < signalDensity s x
  signal_integral : ∀ x ∈ Icc typeLower typeUpper,
    ∫ s in Icc signalLower signalUpper, signalDensity s x = 1
  cdf_differentiable : ∀ s ∈ Icc signalLower signalUpper,
    DifferentiableOn ℝ (cumulativeDensity signalLower signalDensity s) (Icc typeLower typeUpper)
  cdf_derivative_bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc signalLower signalUpper,
    ∀ x ∈ Icc typeLower typeUpper,
      |derivWithin (cumulativeDensity signalLower signalDensity s) (Icc typeLower typeUpper) x| ≤ C
  strict_mlr : ∀ s ∈ Icc signalLower signalUpper, ∀ s' ∈ Icc signalLower signalUpper,
    ∀ x ∈ Icc typeLower typeUpper, ∀ x' ∈ Icc typeLower typeUpper,
      s < s' → x < x' →
        signalDensity s' x' * signalDensity s x > signalDensity s x' * signalDensity s' x

def Population.types (p : Population) : Set ℝ := Icc p.typeLower p.typeUpper

def Population.signals (p : Population) : Set ℝ := Icc p.signalLower p.signalUpper

def Population.typeMeasure (p : Population) : Measure ℝ :=
  (volume.restrict p.types).withDensity (fun x => ENNReal.ofReal (p.density x))

def Population.marginal (p : Population) (s : ℝ) : ℝ :=
  ∫ x in p.types, p.signalDensity s x * p.density x

def Population.signalMeasure (p : Population) : Measure ℝ :=
  (volume.restrict p.signals).withDensity (fun s => ENNReal.ofReal (p.marginal s))

def Population.posterior (p : Population) (x s : ℝ) : ℝ :=
  p.signalDensity s x * p.density x / p.marginal s

structure Market where
  women : Population
  men : Population
  discount : ℝ
  discount_pos : 0 < discount
  discount_lt_one : discount < 1

/-- A stationary profile assigns to each own type `x` and each observed signal `s` the decision
`strategy x s` (`true` means accept). Profiles are extended measurably off their type and signal
supports. Joint measurability is an explicit technical requirement for population integrals. -/
structure StationaryProfile where
  strategy : ℝ → ℝ → Bool
  measurable : Measurable (fun z : ℝ × ℝ => strategy z.1 z.2)

def acceptanceSet (seen : Population) (σ : StationaryProfile) (x : ℝ) : Set ℝ :=
  {s ∈ seen.signals | σ.strategy x s = true}

def partnerAcceptance (own : Population) (σ : StationaryProfile) (x y : ℝ) : ℝ :=
  ∫ r in acceptanceSet own σ x, own.signalDensity r y

def acceptanceProbability (partner own : Population) (σ : StationaryProfile) (s y : ℝ) : ℝ :=
  ∫ x in partner.types, partnerAcceptance own σ x y * partner.posterior x s

def acceptedPayoff (partner own : Population) (β : ℝ) (σ : StationaryProfile) (s y : ℝ) : ℝ :=
  ∫ x in partner.types,
    x / (1 - β) * (partnerAcceptance own σ x y * partner.posterior x s)

/-- The conditional marriage payoff of an own-side agent of type `y` who observes the signal `s`:
the expected value of `x / (1 - β)` (the partner's type `x`, paid every period from the marriage on,
discounted by `β`) under the posterior of `x` given `s`, conditioned on the partner accepting, the
partner side deciding by `σ`. Conditional marriage payoff is assigned zero when acceptance has
probability zero. -/
def marriagePayoff (partner own : Population) (β : ℝ) (σ : StationaryProfile) (s y : ℝ) : ℝ :=
  if acceptanceProbability partner own σ s y = 0 then 0 else
    ∫ x in partner.types, x / (1 - β) *
      (partnerAcceptance own σ x y * partner.posterior x s /
        acceptanceProbability partner own σ s y)

/-- A policy maps a private history, the list of (signal, randomization draw) pairs observed so far
with the current one last, to accept (`true`) or reject (`false`). A private history records all
signals and independent uniform randomization draws. Past own actions are recoverable from the
policy and its history. -/
abbrev Policy := List (ℝ × ℝ) → Bool

def Admissible (π : Policy) : Prop :=
  ∀ t : ℕ, Measurable (fun h : Fin (t + 1) → ℝ × ℝ => π (List.ofFn h))

def stationaryPolicy (σ : StationaryProfile) (y : ℝ) : Policy :=
  fun h => σ.strategy y (h.getLast?.getD (0, 0)).1

def historyMeasure (partner : Population) (t : ℕ) : Measure (Fin (t + 1) → ℝ × ℝ) :=
  Measure.pi (fun _ => partner.signalMeasure.prod (volume.restrict (Icc (0 : ℝ) 1)))

/-- Survival until period `t`, conditional on the private signal and randomization history. -/
def survival (partner own : Population) (σ : StationaryProfile) (y : ℝ)
    (π : Policy) (t : ℕ) (h : Fin (t + 1) → ℝ × ℝ) : ℝ :=
  ∏ i : Fin t, if π ((List.ofFn h).take (i.val + 1)) then
    1 - acceptanceProbability partner own σ (h i.castSucc).1 y else 1

def periodPayoff (partner own : Population) (β : ℝ) (σ : StationaryProfile) (y : ℝ)
    (π : Policy) (t : ℕ) : ℝ :=
  β ^ t * ∫ h, survival partner own σ y π t h *
    (if π (List.ofFn h) then acceptedPayoff partner own β σ (h (Fin.last t)).1 y else 0)
      ∂historyMeasure partner t

/-- Single-period utility is zero. Marriage at `t` pays the partner's type each period
from `t` onward; subsequent meetings occur only if marriage has not occurred. -/
def expectedUtility (partner own : Population) (β : ℝ) (σ : StationaryProfile) (y : ℝ)
    (π : Policy) : ℝ :=
  ∑' t : ℕ, periodPayoff partner own β σ y π t

def IsReservationProfile (own seen : Population) (σ : StationaryProfile) (threshold : ℝ → ℝ) :
    Prop :=
  ∀ y ∈ own.types, threshold y ∈ seen.signals ∧
    ∀ s ∈ seen.signals, (σ.strategy y s = true ↔ threshold y ≤ s)

def UpperThresholds (p : Market) (θhat ωhat : ℝ → ℝ) : Prop :=
  (∀ y ∈ p.men.types, θhat y = p.women.signalUpper) ∧
    ∀ x ∈ p.women.types, ωhat x = p.men.signalUpper

def IsTrivial (p : Market) (E : StationaryProfile → StationaryProfile → Prop)
    (W H : StationaryProfile) (θhat ωhat : ℝ → ℝ) : Prop :=
  E W H ∧ IsReservationProfile p.men p.women H θhat ∧
    IsReservationProfile p.women p.men W ωhat ∧ UpperThresholds p θhat ωhat

def IsNontrivial (p : Market) (E : StationaryProfile → StationaryProfile → Prop)
    (W H : StationaryProfile) (θhat ωhat : ℝ → ℝ) : Prop :=
  E W H ∧ IsReservationProfile p.men p.women H θhat ∧
    IsReservationProfile p.women p.men W ωhat ∧ ¬ UpperThresholds p θhat ωhat

def marriageProbability (p : Market) (W H : StationaryProfile) (x y : ℝ) : ℝ :=
  (∫ s in acceptanceSet p.women H y, p.women.signalDensity s x) *
    ∫ r in acceptanceSet p.men W x, p.men.signalDensity r y

/-- Optimal values against a fixed opposite-side stationary profile. -/
structure BellmanValues (partner own : Population) (β : ℝ) (σ : StationaryProfile) where
  value : ℝ → ℝ → ℝ
  continuation : ℝ → ℝ
  value_integrable : ∀ y ∈ own.types,
    IntegrableOn (fun s => value s y * partner.marginal s) partner.signals
  utility_summable : ∀ y ∈ own.types, ∀ π : Policy, Admissible π →
    Summable (periodPayoff partner own β σ y π)
  optimal_value : ∀ y ∈ own.types,
    continuation y = sSup {u : ℝ | ∃ π : Policy, Admissible π ∧
      u = expectedUtility partner own β σ y π}
  bellman : ∀ s ∈ partner.signals, ∀ y ∈ own.types,
    value s y = max
      (acceptanceProbability partner own σ s y * marriagePayoff partner own β σ s y +
        (1 - acceptanceProbability partner own σ s y) * β * continuation y)
      (β * continuation y)
  continuation_eq : ∀ y ∈ own.types,
    continuation y = ∫ s in partner.signals, value s y * partner.marginal s

/-- Specification of the matching-equilibrium predicate and both populations' optimal values: the
women's profile `W` and the men's profile `H` form an equilibrium exactly when, for almost every
type on each side, following its own stationary strategy is at least as good as every admissible
policy (one that may use the whole private history and randomization) against the other side's
profile; `menValues` and `womenValues` give Bellman values against every opposite-side profile; and
in a trivial equilibrium every pair of types marries with probability zero. -/
structure MatchingEquilibriumSpecification (p : Market) where
  equilibrium : StationaryProfile → StationaryProfile → Prop
  equilibrium_iff : ∀ W H : StationaryProfile, equilibrium W H ↔
    (∀ᵐ x ∂p.women.typeMeasure, ∀ π : Policy, Admissible π →
      expectedUtility p.men p.women p.discount H x π ≤
        expectedUtility p.men p.women p.discount H x (stationaryPolicy W x)) ∧
    (∀ᵐ y ∂p.men.typeMeasure, ∀ π : Policy, Admissible π →
      expectedUtility p.women p.men p.discount W y π ≤
        expectedUtility p.women p.men p.discount W y (stationaryPolicy H y))
  menValues : ∀ W : StationaryProfile, BellmanValues p.women p.men p.discount W
  womenValues : ∀ H : StationaryProfile, BellmanValues p.men p.women p.discount H
  trivial_noMarriage : ∀ W H θhat ωhat, IsTrivial p equilibrium W H θhat ωhat →
    ∀ x ∈ p.women.types, ∀ y ∈ p.men.types, marriageProbability p W H x y = 0

/-- The marriage market with noisy signals: the matching-equilibrium definition and the
optimal-value functional equations of H. Chade, *Matching with noise and the acceptance
curse*, Journal of Economic Theory 129(1):81–113 (2006), Sections 2 and 3.1, equations (1)
and (5), https://doi.org/10.1016/j.jet.2005.01.008 (typeset journal version).

`p.women` contains `f`, `m`, `M`, `x` and `θ`; `p.men` contains `g`, `n`, `N`, `y` and `ω`.
The generic formulas are instantiated in both directions in `menValues` and `womenValues`.
Fresh random meetings, conditionally independent private signals and same-type replacement
are represented by the identical period laws and the survival product. Policies may depend
on the entire private history and on private randomization; deviations are not restricted
to stationary strategies. All type-almost-everywhere clauses use the population densities.

Technical precisions: signal intervals are nondegenerate; densities are normalized;
profiles are jointly measurable and extended off support; CDF differentiation at type
endpoints uses the derivative within the type interval. Conditional marriage payoff is
zero when acceptance has probability zero. Integrability of the value equation and
summability of discounted utility are recorded explicitly. `IsTrivial` and `IsNontrivial`
apply only to reservation-signal equilibria, with thresholds inside their signal supports.

This asks for data specifying a definition and optimal values, not an equilibrium witness,
and states no equilibrium-existence or uniqueness theorem. -/
def_wanted matchingEquilibriumSpecification (p : Market) : MatchingEquilibriumSpecification p

end

end WantedExt.Economics.MarriageMarketWithNoisySignals
