/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Topology.Semicontinuity.Basic

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace WantedExt.Economics.AgentWithPsychologicalPreferencesWanted

abbrev Belief (Θ : Type*) [MeasurableSpace Θ] := ProbabilityMeasure Θ

local instance beliefMeasurableSpace (Θ : Type*) [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] : MeasurableSpace (Belief Θ) :=
  borel (Belief Θ)

local instance beliefBorelSpace (Θ : Type*) [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] : BorelSpace (Belief Θ) := ⟨rfl⟩

abbrev Policy (Θ : Type*) [MeasurableSpace Θ] [TopologicalSpace Θ]
    [OpensMeasurableSpace Θ] := ProbabilityMeasure (Belief Θ)

def BayesPlausible {Θ : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [OpensMeasurableSpace Θ] (μ : Belief Θ) (p : Policy Θ) : Prop :=
  ∀ E : Set Θ, MeasurableSet E →
    (∫⁻ ν, (ν : Measure Θ) E ∂(p : Measure (Belief Θ))) = (μ : Measure Θ) E

def MoreInformative {Θ : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [OpensMeasurableSpace Θ] (μ : Belief Θ) (p q : Policy Θ) : Prop :=
  BayesPlausible μ p ∧ BayesPlausible μ q ∧
    ∃ (r : (q : Measure (Belief Θ)).support → Policy Θ)
      (qSupport : ProbabilityMeasure (q : Measure (Belief Θ)).support),
      Measurable r ∧
      Measure.map Subtype.val (qSupport : Measure (q : Measure (Belief Θ)).support) =
        (q : Measure (Belief Θ)) ∧
      (∀ t, BayesPlausible t.val (r t)) ∧
      ∀ S : Set (Belief Θ), MeasurableSet S →
        (p : Measure (Belief Θ)) S =
          ∫⁻ t, (r t : Measure (Belief Θ)) S
            ∂(qSupport : Measure (q : Measure (Belief Θ)).support)

def expectedUtility {Θ : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ]
    (f : Belief Θ → ℝ) (p : Policy Θ) : EReal :=
  (∫⁻ ν, ENNReal.ofReal (f ν) ∂(p : Measure (Belief Θ))).toEReal -
    (∫⁻ ν, ENNReal.ofReal (-f ν) ∂(p : Measure (Belief Θ))).toEReal

structure PreferenceData (Θ A : Type*) [MeasurableSpace Θ] where
  prior : Belief Θ
  outcomeUtility : A × Θ × Belief Θ → ℝ
  reducedUtility : A × Belief Θ → ℝ
  indirectUtility : Belief Θ → ℝ

def EnvironmentConditions {Θ A : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [OpensMeasurableSpace Θ] [MeasurableSpace A] [TopologicalSpace A]
    (g : PreferenceData Θ A) : Prop :=
  (g.prior : Measure Θ).support = univ ∧
  Measurable g.outcomeUtility ∧
  (∀ a ν, Integrable (fun θ => g.outcomeUtility (a, θ, ν)) (ν : Measure Θ)) ∧
  (∀ a ν, g.reducedUtility (a, ν) =
    ∫ θ, g.outcomeUtility (a, θ, ν) ∂(ν : Measure Θ)) ∧
  (Continuous g.reducedUtility ∨ (Finite Θ ∧ UpperSemicontinuous g.reducedUtility)) ∧
  ∀ ν, (∀ a, g.reducedUtility (a, ν) ≤ g.indirectUtility ν) ∧
    ∃ a, g.reducedUtility (a, ν) = g.indirectUtility ν

def PsychologicalAttitude {Θ A : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [OpensMeasurableSpace Θ] (g : PreferenceData Θ A)
    (compare : EReal → EReal → Prop) : Prop :=
  ∀ (a : A) (p q : Policy Θ), MoreInformative g.prior p q →
    compare (expectedUtility (fun ν => g.reducedUtility (a, ν)) p)
      (expectedUtility (fun ν => g.reducedUtility (a, ν)) q)

def BehavioralAttitude {Θ A : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [OpensMeasurableSpace Θ] (g : PreferenceData Θ A)
    (compare : EReal → EReal → Prop) : Prop :=
  ∀ p q : Policy Θ, MoreInformative g.prior p q →
    compare (expectedUtility g.indirectUtility p) (expectedUtility g.indirectUtility q)

def PsychologicallyInformationLoving {Θ A : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] (g : PreferenceData Θ A) : Prop :=
  PsychologicalAttitude g (fun x y => y ≤ x)

def PsychologicallyInformationAverse {Θ A : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] (g : PreferenceData Θ A) : Prop :=
  PsychologicalAttitude g (fun x y => x ≤ y)

def PsychologicallyInformationNeutral {Θ A : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] (g : PreferenceData Θ A) : Prop :=
  PsychologicalAttitude g (fun x y => x = y)

def BehaviorallyInformationLoving {Θ A : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] (g : PreferenceData Θ A) : Prop :=
  BehavioralAttitude g (fun x y => y ≤ x)

def BehaviorallyInformationAverse {Θ A : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] (g : PreferenceData Θ A) : Prop :=
  BehavioralAttitude g (fun x y => x ≤ y)

def BehaviorallyInformationNeutral {Θ A : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] (g : PreferenceData Θ A) : Prop :=
  BehavioralAttitude g (fun x y => x = y)

def Optimal {Θ A : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [OpensMeasurableSpace Θ] (g : PreferenceData Θ A) (p : Policy Θ) : Prop :=
  BayesPlausible g.prior p ∧
    ∀ q : Policy Θ, BayesPlausible g.prior q →
      expectedUtility g.indirectUtility q ≤ expectedUtility g.indirectUtility p

structure PreferenceSpecification (Θ A : Type*) [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ] where
  agentClass : Set (PreferenceData Θ A)
  informationPolicies : Belief Θ → Set (Policy Θ)
  blackwell : Belief Θ → Policy Θ → Policy Θ → Prop
  psychologicallyLoving : PreferenceData Θ A → Prop
  psychologicallyAverse : PreferenceData Θ A → Prop
  psychologicallyNeutral : PreferenceData Θ A → Prop
  behaviorallyLoving : PreferenceData Θ A → Prop
  behaviorallyAverse : PreferenceData Θ A → Prop
  behaviorallyNeutral : PreferenceData Θ A → Prop
  optimal : PreferenceData Θ A → Policy Θ → Prop

structure SpecificationConditions {Θ A : Type*} [MeasurableSpace Θ]
    [TopologicalSpace Θ] [OpensMeasurableSpace Θ]
    [MeasurableSpace A] [TopologicalSpace A]
    (d : PreferenceSpecification Θ A) : Prop where
  beliefs_compact : CompactSpace (Belief Θ)
  beliefs_metrizable : MetrizableSpace (Belief Θ)
  agentClass_iff : ∀ g, g ∈ d.agentClass ↔ EnvironmentConditions g
  informationPolicies_eq : d.informationPolicies = fun μ => {p | BayesPlausible μ p}
  blackwell_eq : d.blackwell = MoreInformative
  psychologicallyLoving_eq : d.psychologicallyLoving = PsychologicallyInformationLoving
  psychologicallyAverse_eq : d.psychologicallyAverse = PsychologicallyInformationAverse
  psychologicallyNeutral_eq : d.psychologicallyNeutral = PsychologicallyInformationNeutral
  behaviorallyLoving_eq : d.behaviorallyLoving = BehaviorallyInformationLoving
  behaviorallyAverse_eq : d.behaviorallyAverse = BehaviorallyInformationAverse
  behaviorallyNeutral_eq : d.behaviorallyNeutral = BehaviorallyInformationNeutral
  optimal_eq : d.optimal = Optimal

/-- The bundled definition of the class of agents with psychological preferences on nonempty
compact metrizable state and action spaces. Beliefs are Borel probability measures with the
weak topology, again compact and metrizable. Class membership is equivalent, for every utility
datum, to a full-support prior, measurable outcome utility, its reduced integral, joint continuity
or finite-state joint upper semicontinuity, and an attained action maximum as indirect utility.

An information policy `p` is Bayes plausible for the prior `μ` exactly when
`∫ ν(E) dp(ν) = μ(E)` for every Borel state event `E`. For Bayes-plausible policies `p` and `q`,
`p` is more informative than `q` exactly when there exist a measurable
`r : supp(q) → ΔΔΘ` and a probability measure `qSupport` on `supp(q)` whose pushforward under
inclusion is `q`, such that `r(t)` is Bayes plausible for `t` at every support point and
`p(S) = ∫ r(t)(S) dqSupport(t)` for every Borel belief event `S`.

The agent is psychologically information-loving, -averse, or -neutral exactly when, for every
action `a` and all Bayes-plausible policies `p` and `q` with `p` more informative than `q`,
`∫ u(a, ν) dp(ν) ≥ ∫ u(a, ν) dq(ν)`, `∫ u(a, ν) dp(ν) ≤ ∫ u(a, ν) dq(ν)`, or
`∫ u(a, ν) dp(ν) = ∫ u(a, ν) dq(ν)`, respectively, where `u(a, ν)` is reduced utility.
The agent is behaviorally information-loving, -averse, or -neutral exactly when, for all such
policies `p` and `q`, `∫ U(ν) dp(ν) ≥ ∫ U(ν) dq(ν)`, `∫ U(ν) dp(ν) ≤ ∫ U(ν) dq(ν)`, or
`∫ U(ν) dp(ν) = ∫ U(ν) dq(ν)`, respectively, where `U` is indirect utility.
These are predicates associated with each agent. A policy `p` is optimal exactly when it is
Bayes plausible for the prior and `∫ U(ν) dp(ν) ≥ ∫ U(ν) dq(ν)` for every Bayes-plausible `q`.

Outcome sections are explicitly integrable, so their reduced utilities are finite real values.
Policy expectations use positive-part minus negative-part extended integrals in `EReal`, allowing
negative infinity for the upper-bounded payoffs. The support integral uses a probability measure
on the support whose pushforward under inclusion is exactly the less informative policy.

Source: E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience",
American Economic Journal: Microeconomics 10(4) (2018), 67–93,
https://doi.org/10.1257/mic.20160247, Sections I–III, Definitions 1–2 and footnotes 5 and 9. -/
def_wanted agentWithPsychologicalPreferences
    (Θ A : Type*) [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [Nonempty Θ] [CompactSpace Θ] [MetrizableSpace Θ]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [Nonempty A] [CompactSpace A] [MetrizableSpace A] :
    {d : PreferenceSpecification Θ A // SpecificationConditions d}

end WantedExt.Economics.AgentWithPsychologicalPreferencesWanted
