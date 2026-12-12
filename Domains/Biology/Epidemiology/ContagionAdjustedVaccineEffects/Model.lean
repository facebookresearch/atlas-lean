/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Basic.ENNReal.Real

/-!
# Infection times and vaccine-effect estimands in a partnership

The joint treatment is ordered by person, with `false` denoting the first person and `true`
the second. Potential outside times are initially indexed by both treatments: the exclusion
restriction, not the data structure, reduces them to own-treatment potential times.
We use the source's strict event `T < t`, not `T ≤ t`.
-/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

@[expose] public section

namespace Domains.Biology.Epidemiology.ContagionAdjustedVaccineEffects

/-- The joint binary treatment of a pair, in first-person/second-person order.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §2](https://arxiv.org/abs/1912.04151v2). -/
abbrev Assignment := Bool × Bool

/-- Treatment of person `i` in a joint assignment.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §2](https://arxiv.org/abs/1912.04151v2). -/
def arm (i : Bool) (x : Assignment) : Bool := if i then x.2 else x.1

/-- Replacing the treatment of one person while holding the other person's treatment fixed.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Definitions 2 and 3](https://arxiv.org/abs/1912.04151v2). -/
def setArm (i : Bool) (a : Bool) (x : Assignment) : Assignment :=
  if i then (x.1, a) else (a, x.2)

/-- Potential outside and residual times and their observed counterparts. The residual time
is indexed by the partner's infection time and the joint assignment. The covariate pair is in
person order, and the observed treatment is joint. No independence is built into the data.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §2 and §2.1](https://arxiv.org/abs/1912.04151v2).

Extended nonnegative time represents noninfection by `∞`, as in the source's asymmetric case. -/
structure Partnership (Ω C : Type*) where
  /-- Observed joint treatment assignment. -/
  treatment : Ω → Assignment
  /-- Measured baseline covariates of the two partners. -/
  covariates : Ω → C × C
  /-- Potential time to infection from outside the partnership. -/
  outsideTime : Bool → Assignment → Ω → ℝ≥0∞
  /-- Additional potential time to infection given the partner's infection time. -/
  residualTime : Bool → ℝ≥0∞ → Assignment → Ω → ℝ≥0∞
  /-- Realized outside time, latent when the partner is infected first. -/
  actualOutside : Bool → Ω → ℝ≥0∞
  /-- Realized additional time following the partner's first infection. -/
  actualResidual : Bool → Ω → ℝ≥0∞

namespace Partnership

variable {Ω C : Type*}

/-- A person's baseline covariates, extracted from the partnership pair.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §2](https://arxiv.org/abs/1912.04151v2). -/
def ownCovariates (P : Partnership Ω C) (i : Bool) (ω : Ω) : C :=
  if i then (P.covariates ω).2 else (P.covariates ω).1

/-- A representative of an own-treatment outside time, taking the other treatment to be zero.
It represents `Wᵢ(xᵢ)` under Assumption 1; before exclusion it is one of the joint potential times.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Assumption 1](https://arxiv.org/abs/1912.04151v2).

The choice of the zero arm for the representative is a convention of this formalization. -/
def ownOutside (P : Partnership Ω C) (i a : Bool) : Ω → ℝ≥0∞ :=
  P.outsideTime i (setArm i a (false, false))

/-- The infection-time potential outcome when the partner's infection time is fixed to `w`.
It is the outside time if that time is strictly earlier than `w`, and `w + Zᵢ(w,x)` otherwise.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §2.1, Eq. (2)](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def controlledTime (P : Partnership Ω C) (i : Bool) (w : ℝ≥0∞)
    (x : Assignment) (ω : Ω) : ℝ≥0∞ :=
  if P.outsideTime i x ω < w then P.outsideTime i x ω else w + P.residualTime i w x ω

/-- The realized infection time, with the same strict outside-first test as in Eq. (1).

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Eq. (1)](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def observedTime (P : Partnership Ω C) (i : Bool) (ω : Ω) : ℝ≥0∞ :=
  if P.actualOutside i ω < P.actualOutside (!i) ω then P.actualOutside i ω
  else P.actualOutside (!i) ω + P.actualResidual i ω

/-- The natural potential time at assignment `x` with the partner's outside time realized under
partner treatment `b`, keeping the index person's treatment unchanged in that outside-time input.
Under exclusion the partner's outside time depends only on `b`.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Eq. (2) and Corollary 1](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def naturalTime (P : Partnership Ω C) (i b : Bool) (x : Assignment)
    (ω : Ω) : ℝ≥0∞ :=
  P.controlledTime i (P.outsideTime (!i) (setArm (!i) b x) ω) x ω

variable [MeasurableSpace Ω]

/-- The set mass of infection strictly before `t`. For a probability law and a measurable
event `{T < t}` (in particular when `T` is measurable), this is the mean of the source's
indicator `1{T < t}`. `Measure.real` uses Mathlib's convention for infinite mass; all
probability applications here use finite measures.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §2](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def risk (μ : Measure Ω) (T : Ω → ℝ≥0∞) (t : ℝ≥0∞) : ℝ :=
  μ.real (T ⁻¹' Iio t)

/-- Controlled contagion effect, changing the fixed infection time of the partner from `w'` to
`w` without changing treatment. The formula also applies when the two times coincide.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Definition 1](https://arxiv.org/abs/1912.04151v2).

The coincident-time case is the zero extension by the same expression. -/
noncomputable def contagionEffect (P : Partnership Ω C) (μ : Measure Ω) (i : Bool)
    (t w w' : ℝ≥0∞) (x : Assignment) : ℝ :=
  risk μ (P.controlledTime i w x) t - risk μ (P.controlledTime i w' x) t

/-- Controlled susceptibility effect: change the index person's treatment from zero to one,
holding the partner's treatment and infection time fixed.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Definition 2](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def susceptibilityEffect (P : Partnership Ω C) (μ : Measure Ω) (i : Bool)
    (t w : ℝ≥0∞) (x : Assignment) : ℝ :=
  risk μ (P.controlledTime i w (setArm i true x)) t -
    risk μ (P.controlledTime i w (setArm i false x)) t

/-- Controlled infectiousness effect: change partner treatment from zero to one while holding
fixed the partner's infection time and the index person's treatment.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Definition 3](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def infectiousnessEffect (P : Partnership Ω C) (μ : Measure Ω) (i : Bool)
    (t w : ℝ≥0∞) (x : Assignment) : ℝ :=
  risk μ (P.controlledTime i w (setArm (!i) true x)) t -
    risk μ (P.controlledTime i w (setArm (!i) false x)) t

/-- Natural infectiousness effect. Both terms use the partner's outside infection time under
no partner treatment, while the index person's potential outcome switches partner treatment.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Definition 3](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def naturalInfectiousnessEffect (P : Partnership Ω C) (μ : Measure Ω)
    (i : Bool) (t : ℝ≥0∞) (x : Assignment) : ℝ :=
  risk μ (P.naturalTime i false (setArm (!i) true x)) t -
    risk μ (P.naturalTime i false (setArm (!i) false x)) t

/-- Observed attack rate given the index person's treatment, marginal over partner treatment.
When the arm has zero measure, Mathlib's conditioning measure is zero.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §5](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def attackRate (P : Partnership Ω C) (μ : Measure Ω) (i a : Bool)
    (t : ℝ≥0∞) : ℝ :=
  risk (μ[|(fun ω => arm i (P.treatment ω)) ⁻¹' {a}]) (P.observedTime i) t

/-- The observed direct contrast of treated minus untreated attack rates.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §5](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def directEffect (P : Partnership Ω C) (μ : Measure Ω) (i : Bool)
    (t : ℝ≥0∞) : ℝ := P.attackRate μ i true t - P.attackRate μ i false t

/-- Attack-rate efficacy `1 − AR₁/AR₀`, with Mathlib's totalized division at `AR₀ = 0`.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §5](https://arxiv.org/abs/1912.04151v2).

The zero-denominator value is a formalization convention, not a ratio interpretation. -/
noncomputable def attackRateEfficacy (P : Partnership Ω C) (μ : Measure Ω) (i : Bool)
    (t : ℝ≥0∞) : ℝ := 1 - P.attackRate μ i true t / P.attackRate μ i false t

/-- The binary-mediator infectiousness contrast from §5, for an unvaccinated first person.
`Ybin` is that person's binary potential outcome at the given horizon under a binary intervention
on the partner's infection status. Both terms set that status to the partner's status under
joint treatment `(0,1)`. This does not define a binary intervention by arbitrarily choosing an
infection time.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, §5, asymmetric partnership](https://arxiv.org/abs/1912.04151v2). -/
noncomputable def binaryInfectiousnessEfficacy (P : Partnership Ω C) (μ : Measure Ω)
    (Ybin : Bool → Assignment → Ω → Bool) (t : ℝ≥0∞) : ℝ :=
  let partnerStatus := fun ω => decide (P.naturalTime true false (false, true) ω < t)
  μ.real {ω | Ybin (partnerStatus ω) (false, true) ω = true} -
    μ.real {ω | Ybin (partnerStatus ω) (false, false) ω = true}

/-- Consistency of the realized outside and residual times with the observed arm and realized
partner time, almost everywhere. The residual condition is used for positive partner times.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Assumption 4](https://arxiv.org/abs/1912.04151v2). -/
structure Consistency (P : Partnership Ω C) (μ : Measure Ω) : Prop where
  /-- The realized outside time agrees with the potential time in the observed arm. -/
  outside_consistent : ∀ i,
    P.actualOutside i =ᵐ[μ] fun ω => P.outsideTime i (P.treatment ω) ω
  /-- The observed residual agrees with its potential value at the realized partner time. -/
  residual_consistent : ∀ i, ∀ᵐ ω ∂μ, 0 < P.actualOutside (!i) ω →
    P.actualResidual i ω = P.residualTime i (P.actualOutside (!i) ω) (P.treatment ω) ω

variable [MeasurableSpace C] [StandardBorelSpace Ω]

/-- The paper's first three assumptions expressed by Mathlib conditional independence.
The first assumption imposes exclusion, conditional independence of outside times given
joint covariates, and independence from partner covariates given own covariates. The second
concerns residual time and same-arm partner outside time. The third is *separate* exchangeability
of each own outside time and each fixed-time residual with the joint assignment, not joint
exchangeability of the collection of potential times.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Assumptions 1–3](https://arxiv.org/abs/1912.04151v2). -/
structure Exchangeability (P : Partnership Ω C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : Measurable P.covariates) : Prop where
  /-- Own-treatment exclusion on outside infection times. -/
  exclusion : ∀ i x, P.outsideTime i x =ᵐ[μ] P.ownOutside i (arm i x)
  /-- Conditional independence of the two outside infection times. -/
  outside_indep : ∀ x : Assignment,
    P.ownOutside false x.1 ⟂ᵢ[P.covariates, hL; μ] P.ownOutside true x.2
  /-- Conditional independence from the partner's baseline covariates. -/
  outside_indep_partnerCovariates : ∀ i a,
    P.ownOutside i a ⟂ᵢ[P.ownCovariates i, (by
        cases i
        · exact hL.fst
        · exact hL.snd); μ] P.ownCovariates (!i)
  /-- Same-arm initial-infection exchangeability at each positive partner time. -/
  residual_indep_partnerOutside : ∀ i x w, 0 < w →
    P.residualTime i w x ⟂ᵢ[P.covariates, hL; μ] P.ownOutside (!i) (arm (!i) x)
  /-- Separate own outside-time exchangeability with the joint treatment. -/
  outside_indep_treatment : ∀ i a,
    P.ownOutside i a ⟂ᵢ[P.covariates, hL; μ] P.treatment
  /-- Separate residual exchangeability with the joint treatment. -/
  residual_indep_treatment : ∀ i x w, 0 < w →
    P.residualTime i w x ⟂ᵢ[P.covariates, hL; μ] P.treatment

/-- Positivity of the outside-time and residual distributions at positive finite cutoffs,
and positivity of each joint treatment cell. Conditional probabilities are expressed almost
surely via conditional expectations on the indicated covariate and assignment sigma algebras.
The outside-time clause uses the partner's time given own treatment and covariates as printed.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Assumption 5](https://arxiv.org/abs/1912.04151v2).

The residual clause uses the joint assignment and covariates; the source prints an own-arm
subscript on the value of the joint assignment. Almost-sure versions are this formalization's
convention for conditioning on general covariates. -/
def Positivity (P : Partnership Ω C) (μ : Measure Ω) : Prop :=
  (∀ (i : Bool) (w : ℝ≥0), 0 < w → ∀ᵐ ω ∂μ,
    (μ⟦P.actualOutside (!i) ⁻¹' Iio (w : ℝ≥0∞) |
      MeasurableSpace.comap (fun v => (arm i (P.treatment v), P.ownCovariates i v))
        inferInstance⟧) ω ∈ Ioo 0 1) ∧
  (∀ (i : Bool) (z : ℝ≥0), 0 < z → ∀ᵐ ω ∂μ,
    (μ⟦P.actualResidual (!i) ⁻¹' Iio (z : ℝ≥0∞) |
      MeasurableSpace.comap (fun v => (P.treatment v, P.covariates v)) inferInstance⟧) ω
      ∈ Ioo 0 1) ∧
  (∀ x : Assignment, ∀ᵐ ω ∂μ,
    (μ⟦P.treatment ⁻¹' {x} | MeasurableSpace.comap P.covariates inferInstance⟧) ω ∈ Ioo 0 1)

/-- The paper's separate cross-world condition: for a different partner arm `b`, the residual
at each fixed partner time is conditionally independent of the partner's outside time in arm
`b`, given the joint baseline covariates.

Source: Cai, Loh and Crawford, [arXiv:1912.04151v2, Assumption 6](https://arxiv.org/abs/1912.04151v2). -/
def CrossWorldExchangeability (P : Partnership Ω C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : Measurable P.covariates) : Prop :=
  ∀ i x w b, b ≠ arm (!i) x →
    P.residualTime i w x ⟂ᵢ[P.covariates, hL; μ] P.ownOutside (!i) b

end Partnership

end Domains.Biology.Epidemiology.ContagionAdjustedVaccineEffects
