/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal

namespace Economics.StochasticRenewableResourceConservation

abbrev ShockPath := ℕ → ℝ
abbrev EscapementPolicy := ℕ → ShockPath → ℝ

/-- Data for the discrete-time stochastic harvesting problem. Functions are extended to
all real arguments. The model requires the growth extension to be measurable; its economic
regularity assumptions concern only nonnegative stocks and shocks in the specified interval. -/
structure HarvestingData where
  a : ℝ
  b : ℝ
  μ : Measure ℝ
  pathLaw : Measure ShockPath
  f : ℝ → ℝ → ℝ
  u : ℝ → EReal
  δ : ℝ
  upperStock : ℝ
  initialStock : ℝ
  blissPoint : ℝ≥0∞

namespace HarvestingData

noncomputable def growthDerivative (D : HarvestingData) (x r : ℝ) : ℝ :=
  deriv (fun z => D.f z r) x

noncomputable def marginalUtility (D : HarvestingData) (c : ℝ) : ℝ :=
  deriv (fun z => (D.u z).toReal) c

noncomputable def minimumGrowth (D : HarvestingData) : EReal :=
  ⨅ r : Set.Icc D.a D.b,
    liminf (fun x : ℝ => (D.growthDerivative x r : EReal))
      (nhdsWithin 0 (Set.Ioi 0))

/-- The supremum is in the nonnegative extended reals, so the empty supremum is zero. -/
noncomputable def averageProductThreshold (D : HarvestingData) (r : ℝ) : ℝ≥0∞ :=
  if liminf (fun x : ℝ => (D.f x r / x : EReal))
      (nhdsWithin 0 (Set.Ioi 0)) < ⊤ then
    sSup {v : ℝ≥0∞ | ∃ x : ℝ, 0 < x ∧ v = ENNReal.ofReal x ∧
      ∀ z : ℝ, 0 < z → D.f z r / z ≤ D.f x r / x}
  else 0

noncomputable def maximumAverageProductThreshold (D : HarvestingData) : ℝ≥0∞ :=
  ⨆ r : Set.Icc D.a D.b, D.averageProductThreshold r

/-- At date `t` only shocks with index less than `t` have been observed. -/
def Nonanticipating (p : EscapementPolicy) : Prop :=
  ∀ t, Measurable (p t) ∧ ∀ ω ω' : ShockPath,
    (∀ i, i < t → ω i = ω' i) → p t ω = p t ω'

def stock (D : HarvestingData) (y : ℝ) (p : EscapementPolicy)
    (ω : ShockPath) : ℕ → ℝ
  | 0 => y
  | t + 1 => D.f (p t ω) (ω t)

def harvest (D : HarvestingData) (y : ℝ) (p : EscapementPolicy)
    (t : ℕ) (ω : ShockPath) : ℝ :=
  D.stock y p ω t - p t ω

def Admissible (D : HarvestingData) (y : ℝ) (p : EscapementPolicy) : Prop :=
  Nonanticipating p ∧ ∀ᵐ ω ∂D.pathLaw, ∀ t,
    0 ≤ p t ω ∧ p t ω ≤ D.stock y p ω t

noncomputable def positiveWelfare (D : HarvestingData) (y : ℝ)
    (p : EscapementPolicy) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' t : ℕ,
    ENNReal.ofReal (D.δ ^ t) * (D.u (D.harvest y p t ω)).toENNReal ∂D.pathLaw

noncomputable def negativeWelfare (D : HarvestingData) (y : ℝ)
    (p : EscapementPolicy) : ℝ≥0∞ :=
  ∫⁻ ω, ∑' t : ℕ,
    ENNReal.ofReal (D.δ ^ t) * (-D.u (D.harvest y p t ω)).toENNReal ∂D.pathLaw

/-- Expected discounted utility, with a possibly infinite negative part. -/
noncomputable def welfare (D : HarvestingData) (y : ℝ)
    (p : EscapementPolicy) : EReal :=
  (D.positiveWelfare y p : EReal) - (D.negativeWelfare y p : EReal)

noncomputable def Optimal (D : HarvestingData) (y : ℝ)
    (p : EscapementPolicy) : Prop :=
  D.Admissible y p ∧ ∀ q : EscapementPolicy,
    D.Admissible y q → D.welfare y q ≤ D.welfare y p

/-- First-date escapements of optimal policies, compared with all admissible policies. -/
noncomputable def optimalEscapements (D : HarvestingData) (y : ℝ) : Set ℝ :=
  {x | ∃ p : EscapementPolicy, D.Optimal y p ∧ ∀ᵐ ω ∂D.pathLaw, p 0 ω = x}

def stationaryStock (D : HarvestingData) (H : ℝ → ℝ) (y : ℝ)
    (ω : ShockPath) : ℕ → ℝ
  | 0 => y
  | t + 1 => D.f (H (D.stationaryStock H y ω t)) (ω t)

def stationaryPolicy (D : HarvestingData) (H : ℝ → ℝ) (y : ℝ) : EscapementPolicy :=
  fun t ω => H (D.stationaryStock H y ω t)

/-- The stationary optimal selections considered in the source. Optimality is relative
to all nonanticipating admissible policies, from every positive initial stock. -/
noncomputable def StationaryOptimalSelection (D : HarvestingData) (H : ℝ → ℝ) : Prop :=
  Measurable H ∧
    (∀ y : ℝ, 0 < y → H y ∈ D.optimalEscapements y) ∧
    ∀ y : ℝ, 0 < y → D.Optimal y (D.stationaryPolicy H y)

end HarvestingData

/-- The model assumptions of Mitra and Roy. Growth is represented by a globally measurable
extension of its continuous restriction to the economic domain, so stationary policy
coordinates remain measurable on the full shock-path space. Extended utility is finite at
positive consumption. Finiteness of the positive welfare part is recorded explicitly to specify
unambiguous extended expected utility; it follows from the stock and utility bounds. -/
structure HarvestingModel extends HarvestingData where
  a_positive : 0 < a
  a_lt_b : a < b
  shock_probability : IsProbabilityMeasure μ
  shock_support : μ (Set.Icc a b) = 1
  path_probability : IsProbabilityMeasure pathLaw
  shocks_independent : ProbabilityTheory.iIndepFun (fun t ω => ω t) pathLaw
  shocks_same_law : ∀ t : ℕ, Measure.map (fun ω : ShockPath => ω t) pathLaw = μ
  growth_measurable : Measurable (Function.uncurry f)
  growth_nonnegative : ∀ x : ℝ, 0 ≤ x → ∀ r ∈ Set.Icc a b, 0 ≤ f x r
  growth_strictMono : ∀ r ∈ Set.Icc a b, StrictMonoOn (fun x => f x r) (Set.Ici 0)
  growth_monotone_shock : ∀ x : ℝ, 0 ≤ x → MonotoneOn (f x) (Set.Icc a b)
  growth_zero : ∀ r ∈ Set.Icc a b, f 0 r = 0
  growth_continuous : ContinuousOn (fun z : ℝ × ℝ => f z.1 z.2)
    (Set.Ici 0 ×ˢ Set.Icc a b)
  growth_differentiable : ∀ x : ℝ, 0 < x → ∀ r ∈ Set.Icc a b,
    DifferentiableAt ℝ (fun z => f z r) x
  growth_derivative_continuous : ContinuousOn
    (fun z : ℝ × ℝ => toHarvestingData.growthDerivative z.1 z.2)
    (Set.Ioi 0 ×ˢ Set.Icc a b)
  upperStock_positive : 0 < upperStock
  growth_below_diagonal : ∀ x : ℝ, upperStock ≤ x → f x b < x
  initialStock_positive : 0 < initialStock
  initialStock_le_upperStock : initialStock ≤ upperStock
  minimumGrowth_positive : 0 < toHarvestingData.minimumGrowth
  growth_concave_above_threshold : ∀ r ∈ Set.Icc a b,
    ConcaveOn ℝ {x : ℝ | 0 ≤ x ∧
      toHarvestingData.averageProductThreshold r ≤ ENNReal.ofReal x} (fun x => f x r)
  shock_strict_improvement : ∀ x : ℝ, 0 < x → ∀ᵐ r ∂μ, f x a < f x r
  utility_no_top : ∀ c : ℝ, 0 ≤ c → u c ≠ ⊤
  utility_finite_positive : ∀ c : ℝ, 0 < c → u c ≠ ⊥
  utility_concave : ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → ∀ α β : ℝ,
    0 ≤ α → 0 ≤ β → α + β = 1 →
      (α : EReal) * u c + (β : EReal) * u d ≤ u (α * c + β * d)
  utility_right_limit : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds (u 0))
  utility_differentiable : ∀ c : ℝ, 0 < c →
    DifferentiableAt ℝ (fun z => (u z).toReal) c
  marginalUtility_continuous : ContinuousOn toHarvestingData.marginalUtility (Set.Ioi 0)
  utility_derivative_regime :
    (∃ ξ : ℝ, 0 < ξ ∧ blissPoint = ENNReal.ofReal ξ ∧
      (∀ c : ℝ, 0 < c → c < ξ → 0 < toHarvestingData.marginalUtility c) ∧
      ∀ c : ℝ, ξ < c → toHarvestingData.marginalUtility c < 0) ∨
    (blissPoint = ⊤ ∧ ∀ c : ℝ, 0 < c → 0 < toHarvestingData.marginalUtility c)
  discount_positive : 0 < δ
  discount_lt_one : δ < 1
  positiveWelfare_finite : ∀ y : ℝ, 0 < y → ∀ p : EscapementPolicy,
    toHarvestingData.Admissible y p → toHarvestingData.positiveWelfare y p < ⊤
  viable : ∀ y : ℝ, 0 < y → ∃ p : EscapementPolicy,
    toHarvestingData.Admissible y p ∧ ⊥ < toHarvestingData.welfare y p

/-- The three conservation notions, each quantified over every measurable stationary
optimal selection. Almost-sure statements are separate for each stock and selection. -/
structure ConservationNotions (M : HarvestingModel) where
  safeStandard : ℝ → Prop
  globalConservation : Prop
  extinction : ℝ → Prop
  safeStandard_iff : ∀ yStar : ℝ,
    safeStandard yStar ↔ 0 < yStar ∧ ∀ y : ℝ, yStar < y → ∀ H : ℝ → ℝ,
      M.toHarvestingData.StationaryOptimalSelection H →
        ∀ᵐ ω ∂M.pathLaw, (yStar : EReal) ≤
          liminf (fun t : ℕ => (M.toHarvestingData.stationaryStock H y ω t : EReal)) atTop
  globalConservation_iff : globalConservation ↔ ∀ ε : ℝ, 0 < ε →
    ∃ yStar : ℝ, 0 < yStar ∧ yStar < ε ∧ safeStandard yStar
  extinction_iff : ∀ y : ℝ, extinction y ↔ 0 < y ∧ ∀ H : ℝ → ℝ,
    M.toHarvestingData.StationaryOptimalSelection H →
      ∀ᵐ ω ∂M.pathLaw,
        Tendsto (M.toHarvestingData.stationaryStock H y ω) atTop (nhds 0)

/-- Safe standards of conservation, global conservation, and extinction in the discrete-time
stochastic renewable-resource harvesting model: a positive safe standard bounds the almost-sure
lower limit of optimal stocks from every larger initial stock; global conservation means safe
standards in every positive neighborhood of zero; extinction means almost-sure convergence to
zero from the specified positive stock. Each definition ranges over all measurable stationary
optimal selections, with optimality compared against all admissible nonanticipating policies.

Source: T. Mitra and S. Roy, "Optimal exploitation of renewable resources under uncertainty and
the extinction of species", Economic Theory 28(1):1–23 (2006),
https://doi.org/10.1007/s00199-005-0618-5, Sections 2, 3.1, and 3.2, especially (3.5)–(3.7).
Growth is extended measurably to all real stock and shock arguments; this convention ensures
measurability of stationary stock and policy coordinates without adding economic restrictions
outside the nonnegative-stock, interval-shock domain. The right limits and lower limits use the
indicated one-sided filters and extended reals. Average-product thresholds use the nonnegative
extended-real supremum, including zero for an empty maximizer set. Positive-part finiteness is
made explicit for extended expected welfare. This declaration specifies definitions, without
asserting conservation or extinction occurs. -/
def_wanted stochasticRenewableResourceConservation (M : HarvestingModel) : ConservationNotions M

end Economics.StochasticRenewableResourceConservation
