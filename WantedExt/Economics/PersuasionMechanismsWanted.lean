/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Ring

/-! # Persuasion mechanisms for a privately informed receiver -/

@[expose] public section

namespace WantedExt.Economics.PersuasionMechanismsWanted

open MeasureTheory ProbabilityTheory Set unitInterval

noncomputable section

structure Setup where
  F : Measure I
  G : Measure I
  stateProbability : IsProbabilityMeasure F
  typeProbability : IsProbabilityMeasure G
  meanInterior : 0 < (∫ ω, (ω : ℝ) ∂F) ∧ (∫ ω, (ω : ℝ) ∂F) < 1
  ρ : I → ℝ
  weightMeasurable : Measurable ρ
  weightBounded : ∃ C : ℝ, ∀ r : I, |ρ r| ≤ C

abbrev Mechanism := {π : I × I → I // Measurable π}

abbrev Experiment := {μ : Kernel I I // IsMarkovKernel μ}

def deviationUtility (F : Measure I) (π : Mechanism)
    (r rhat : I) (a₀ a₁ : Fin 2) : ℝ :=
  ∫ ω, ((a₀.val : ℝ) * (1 - (π.val (ω, rhat) : ℝ)) +
    (a₁.val : ℝ) * (π.val (ω, rhat) : ℝ)) * ((ω : ℝ) - (r : ℝ)) ∂F

def interimAction (F : Measure I) (π : Mechanism) (rhat : I) : ℝ :=
  ∫ ω, (π.val (ω, rhat) : ℝ) ∂F

def interimStateAction (F : Measure I) (π : Mechanism) (rhat : I) : ℝ :=
  ∫ ω, (ω : ℝ) * (π.val (ω, rhat) : ℝ) ∂F

theorem obedientDeviationUtility_eq (F : Measure I) [IsProbabilityMeasure F]
    (π : Mechanism) (r rhat : I) :
    deviationUtility F π r rhat 0 1 =
      interimStateAction F π rhat - interimAction F π rhat * (r : ℝ) := by
  have hπ : Measurable (fun ω : I => (π.val (ω, rhat) : ℝ)) :=
    measurable_subtype_coe.comp (π.property.comp (measurable_id.prodMk measurable_const))
  have hq : Integrable (fun ω : I => (π.val (ω, rhat) : ℝ)) F :=
    (integrable_const (1 : ℝ)).mono' hπ.aestronglyMeasurable (ae_of_all F fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (π.val (ω, rhat)).property.1]
      exact (π.val (ω, rhat)).property.2)
  have hp : Integrable (fun ω : I => (ω : ℝ) * (π.val (ω, rhat) : ℝ)) F :=
    hq.bdd_mul measurable_subtype_coe.aestronglyMeasurable (ae_of_all F fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg ω.property.1]
      exact ω.property.2)
  simp only [deviationUtility, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
    zero_mul, one_mul, zero_add, interimStateAction, interimAction]
  calc
    (∫ ω, (π.val (ω, rhat) : ℝ) * ((ω : ℝ) - (r : ℝ)) ∂F) =
        ∫ ω, ((ω : ℝ) * (π.val (ω, rhat) : ℝ) -
          (π.val (ω, rhat) : ℝ) * (r : ℝ)) ∂F := by
      apply integral_congr_ae
      exact ae_of_all F fun ω => by ring
    _ = _ := by rw [integral_sub hp (hq.mul_const (r : ℝ)), integral_mul_const]

structure PersuasionDefinitions where
  stateTypeLaw : Measure (I × I)
  stateMean : ℝ
  receiverUtility : I → I → Fin 2 → ℝ
  senderUtility : I → I → Fin 2 → ℝ
  mechanisms : Set (I × I → I)
  deviationUtility : Mechanism → I → I → Fin 2 → Fin 2 → ℝ
  interimUtility : Mechanism → I → ℝ
  interimAction : Mechanism → I → ℝ
  interimStateAction : Mechanism → I → ℝ
  IncentiveCompatible : Mechanism → Prop
  Implementable : (I → ℝ) → (I → ℝ) → Prop
  experiments : Set (Kernel I I)
  Direct : Experiment → Prop
  messageCDF : Experiment → I → ℝ → ℝ
  messageCDFLeft : Experiment → I → ℝ → ℝ
  EquivalentToExperiment : Mechanism → Prop
  ImplementableByExperiment : (I → ℝ) → (I → ℝ) → Prop
  fullDisclosureUtility : I → ℝ
  noDisclosureUtility : I → ℝ

structure Defines (S : Setup) (d : PersuasionDefinitions) : Prop where
  stateTypeLaw_eq : d.stateTypeLaw = S.F.prod S.G
  stateMean_eq : d.stateMean = ∫ ω, (ω : ℝ) ∂S.F
  receiverUtility_eq : d.receiverUtility =
    fun (ω r : I) (a : Fin 2) => (a.val : ℝ) * ((ω : ℝ) - (r : ℝ))
  senderUtility_eq : d.senderUtility =
    fun (ω r : I) (a : Fin 2) => (a.val : ℝ) + S.ρ r * d.receiverUtility ω r a
  mechanisms_eq : d.mechanisms = {π | Measurable π}
  deviationUtility_eq : d.deviationUtility = deviationUtility S.F
  interimUtility_eq : d.interimUtility = fun π r => d.deviationUtility π r r 0 1
  interimAction_eq : d.interimAction = interimAction S.F
  interimStateAction_eq : d.interimStateAction = interimStateAction S.F
  incentiveCompatible_eq : d.IncentiveCompatible = fun π =>
    ∀ (r rhat : I) (a₀ a₁ : Fin 2),
      d.deviationUtility π r rhat a₀ a₁ ≤ d.interimUtility π r
  implementable_eq : d.Implementable = fun U q =>
    ∃ π : Mechanism, d.IncentiveCompatible π ∧
      U = d.interimUtility π ∧ q = d.interimAction π
  experiments_eq : d.experiments = {μ | IsMarkovKernel μ}
  direct_eq : d.Direct = fun (μ : Experiment) =>
    condExp (MeasurableSpace.comap (Prod.snd : I × I → I) inferInstance)
      (S.F.compProd μ.val) (fun x : I × I => (x.1 : ℝ)) =ᵐ[S.F.compProd μ.val]
        (fun x : I × I => (x.2 : ℝ))
  messageCDF_eq : d.messageCDF = fun (μ : Experiment) (ω : I) (r : ℝ) =>
    cdf ((μ.val ω).map (Subtype.val : I → ℝ)) r
  messageCDFLeft_eq : d.messageCDFLeft = fun μ ω r =>
    Function.leftLim (d.messageCDF μ ω) r
  equivalentToExperiment_eq : d.EquivalentToExperiment = fun π =>
    ∃ μ : Experiment, d.Direct μ ∧ ∀ ω r : I,
      1 - d.messageCDF μ ω (r : ℝ) ≤ (π.val (ω, r) : ℝ) ∧
        (π.val (ω, r) : ℝ) ≤ 1 - d.messageCDFLeft μ ω (r : ℝ)
  implementableByExperiment_eq : d.ImplementableByExperiment = fun U q =>
    ∃ π : Mechanism, d.IncentiveCompatible π ∧
      U = d.interimUtility π ∧ q = d.interimAction π ∧ d.EquivalentToExperiment π
  fullDisclosureUtility_eq : d.fullDisclosureUtility = fun r =>
    ∫ ω in Icc r 1, ((ω : ℝ) - (r : ℝ)) ∂S.F
  noDisclosureUtility_eq : d.noDisclosureUtility =
    fun (r : I) => max (d.stateMean - (r : ℝ)) 0

/--
**Persuasion mechanisms for a privately informed receiver.** For the probability laws
`F, G` and bounded measurable `ρ` in `S`, with `0 < ∫ ω, ω dF < 1`, this package fixes
the independent state/type law to `F.prod G`, and defines the following notions.

Binary actions are `Fin 2`; `u(ω,r,a) = a(ω-r)` and `v(ω,r,a) = a + ρ(r)u(ω,r,a)`.
The set of mechanisms is `{π : I × I → I | Measurable π}`, where `I = [0,1]`.
Deviation utility is `Uπ(r,rhat,a₀,a₁) = ∫ [a₀(1-π(ω,rhat)) + a₁π(ω,rhat)](ω-r) dF`;
`Uπ(r) = Uπ(r,r,0,1)`, `qπ(rhat) = ∫ π(ω,rhat) dF`, and
`pπ(rhat) = ∫ ωπ(ω,rhat) dF`. Incentive compatibility is
`∀ r rhat a₀ a₁, Uπ(r,rhat,a₀,a₁) ≤ Uπ(r)`; implementability is
`∃ π, IC(π) ∧ U = Uπ ∧ q = qπ`.

Experiments are measurable Markov kernels `μ : Kernel I I`. Directness is
`E[ω | m] = m` almost everywhere under `F.compProd μ`, conditioned on the
sigma-algebra generated by the message. Their CDF is that of the pushforward
message law on `ℝ`, and `μ(r⁻ | ω)` is its real left limit, including at `r = 0`.
Equivalence is `∃ μ, Direct(μ) ∧ ∀ ω r, 1-μ(r | ω) ≤ π(ω,r) ≤ 1-μ(r⁻ | ω)`.
Experiment implementability is `∃ π, IC(π) ∧ U = Uπ ∧ q = qπ ∧ Equivalent(π)`.
The benchmarks are `Ubar(r) = ∫_[r,1] (ω-r) dF` and
`Uunder(r) = max (∫ ω, ω dF - r) 0`.

Every component is fixed by the equations in `Defines`; no mechanism is selected.
The identity `Uπ(r,rhat,0,1) = pπ(rhat)-qπ(rhat)r` is proved separately,
rather than imposed as a defining condition.

Source: A. Kolotilin, T. Mylovanov, A. Zapechelnyuk and M. Li,
"Persuasion of a privately informed receiver", *Econometrica* 85(6) (2017), 1949–1964,
https://doi.org/10.3982/ECTA13251, §§2.1–2.3 and §§3.1–3.2.
-/
def_wanted persuasionMechanism (S : Setup) : {d : PersuasionDefinitions // Defines S d}

theorem PersuasionDefinitions.obedientDeviationUtility_eq (S : Setup)
    (D : {d : PersuasionDefinitions // Defines S d}) (π : Mechanism) (r rhat : I) :
    D.val.deviationUtility π r rhat 0 1 =
      D.val.interimStateAction π rhat - D.val.interimAction π rhat * (r : ℝ) := by
  let : IsProbabilityMeasure S.F := S.stateProbability
  rw [D.property.deviationUtility_eq, D.property.interimStateAction_eq,
    D.property.interimAction_eq]
  exact WantedExt.Economics.PersuasionMechanismsWanted.obedientDeviationUtility_eq S.F π r rhat

end

end WantedExt.Economics.PersuasionMechanismsWanted
