/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.Atomless
public import MathlibExt.Probability.Independence.FubiniExtension
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Idiosyncratic signal processes

The setting of Sun and Yannelis's large economies with asymmetric information: an atomless
probability space `(I, 𝓘, λ)` of agents, a finite set `S` of states of nature, a finite set `T⁰` of
private signals, a measurable space `(T, 𝒯)` of signal profiles `t : I → T⁰` that splits, for every
agent `i`, as the product of the other agents' signals and agent `i`'s own signal, a probability
measure `P` on `S × T` that gives every state positive probability, and, for every state `s`, a
Fubini extension `λ ⊠ Pᵀ_s` of `λ ⊗ Pᵀ_s` on one σ-algebra `𝓘 ⊠ 𝒯`, where `Pᵀ_s` is the
conditional distribution of the signal profile given the state (`stateProfileLaw`). The data are
recorded by `IsSignalSetting`.

A process `F : I × T → G⁰` into a finite set, measurable for `𝓘 ⊠ 𝒯`, is an idiosyncratic signal
process (`IsIdiosyncraticSignalProcess`) when one agent's private signal changes the derived
signals of only a `λ`-null set of agents, for almost every agent, and `F` is essentially pairwise
independent conditioned on each state. The process `F(i, t) = tᵢ` has the first property
(`negligibleInfluence_signal`).

Signal profiles are modelled by a type `T` with an injective map `sig : T → I → T⁰`, `sig t i`
being agent `i`'s signal `tᵢ`.

## References

* Y. Sun and N. C. Yannelis, *Perfect competition in asymmetric information economies:
  compatibility of efficiency and incentives*, Journal of Economic Theory 134 (2007), 175–194,
  read in the published version hosted by the author: Section 2 (pp. 177–179), Section 3.2
  (Definition 4 and Remark 1, p. 181) and the Appendix (Definition 6, p. 189, Lemma 1,
  pp. 189–190, and Definition 7, p. 190).
* Y. Sun, *The exact law of large numbers via Fubini extension and characterization of insurable
  risks*, Journal of Economic Theory 126 (2006), 31–69, Definitions 2.2 and 2.7.
-/

namespace Domains.Economics.IdiosyncraticSignalProcess

open MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

variable {I : Type*} [MeasurableSpace I] {S : Type*} [MeasurableSpace S]
  {T₀ : Type*} {T : Type*} [MeasurableSpace T] {G : Type*} [MeasurableSpace G]

/-- **Conditional distribution of the signal profile given the state.** For a probability measure
`P` on `S × T` and a state `s`, the distribution `Pᵀ_s` of the signal profile conditioned on the
state being `s`: `Pᵀ_s(B) = P({s} × B) / P({s} × T)`.

Source: Y. Sun and N. C. Yannelis, *Perfect competition in asymmetric information economies:
compatibility of efficiency and incentives*, Journal of Economic Theory 134 (2007), 175–194,
read in the published version hosted by the author, Section 2 (pp. 177–179). -/
public def stateProfileLaw (P : Measure (S × T)) (s : S) : Measure T :=
  (P[|Prod.fst ⁻¹' {s}]).map Prod.snd

open Classical in
/-- **The setting of an idiosyncratic signal process.** The data `(λ, sig, P, 𝓘 ⊠ 𝒯, λ ⊠ Pᵀ)`
form the setting of Sun and Yannelis's large economy with asymmetric information, over an agent
space `(I, 𝓘)`, a finite state set `S` with its power set, a finite signal set `T⁰` and signal
profiles `(T, 𝒯)` read through `sig : T → I → T⁰`, when:

* `λ` is an atomless probability measure on the agents;
* `sig` is injective, so that profiles are functions `t : I → T⁰`, and for every profile `t`, agent
  `i` and signal `a` the profile `(t₋ᵢ, a)` equal to `t` off `i` and to `a` at `i` is a profile;
* for every agent `i`, `𝒯` is the product of a σ-algebra on the other agents' signals `t₋ᵢ` with
  the power set of `T⁰`, pulled back along `t ↦ (t₋ᵢ, tᵢ)`; with the previous item this says that
  `(T, 𝒯)` is the product of `T₋ᵢ` and `T⁰`;
* `P` is a probability measure on `S × T` giving every state positive probability;
* for every state `s`, `(I × T, 𝓘 ⊠ 𝒯, λ ⊠ Pᵀ_s)` is a Fubini extension of `λ ⊗ Pᵀ_s`, where
  `Pᵀ_s` is the conditional distribution of the profile given `s` (`stateProfileLaw`), with one
  σ-algebra `𝓘 ⊠ 𝒯` for all states.

Source: Y. Sun and N. C. Yannelis, *Perfect competition in asymmetric information economies:
compatibility of efficiency and incentives*, Journal of Economic Theory 134 (2007), 175–194,
read in the published version hosted by the author, Section 2 (pp. 177–179). -/
public structure IsSignalSetting [Fintype S] [DiscreteMeasurableSpace S] [Fintype T₀]
    (lam : Measure I) (sig : T → I → T₀) (P : Measure (S × T))
    (mW : MeasurableSpace (I × T)) (Q : S → Measure[mW] (I × T)) : Prop where
  /-- The agent space is a probability space. -/
  isProbabilityMeasure_lam : IsProbabilityMeasure lam
  /-- The agent space is atomless. -/
  isAtomless : IsAtomless lam
  /-- Profiles are functions from agents to signals. -/
  injective : Function.Injective sig
  /-- Changing one agent's signal in a profile gives a profile. -/
  exists_update : ∀ t i a, ∃ t', sig t' = Function.update (sig t) i a
  /-- For every agent, `𝒯` is a product of a σ-algebra on the other agents' signals with the power
  set of the agent's own signals. -/
  product : ∀ i, ∃ m : MeasurableSpace ({j // j ≠ i} → T₀),
    ‹MeasurableSpace T› = MeasurableSpace.comap
      (fun t => ((fun j : {j // j ≠ i} => sig t j), sig t i))
      (m.comap Prod.fst ⊔ (⊤ : MeasurableSpace T₀).comap Prod.snd)
  /-- `P` is a probability measure. -/
  isProbabilityMeasure_P : IsProbabilityMeasure P
  /-- Every state has positive probability. -/
  state_pos : ∀ s, P (Prod.fst ⁻¹' {s}) ≠ 0
  /-- For every state, the extension is a Fubini extension of `λ ⊗ Pᵀ_s`. -/
  isFubiniExtension : ∀ s, IsFubiniExtension lam (stateProfileLaw P s) mW (Q s)

/-- **Idiosyncratic signal process.** In the setting `(λ, sig, P, 𝓘 ⊠ 𝒯, λ ⊠ Pᵀ)`
(`IsSignalSetting`), a process `F : I × T → G⁰` into a finite set `G⁰` with its power set,
`F(i, t)` being agent `i`'s derived signal at the profile `t`, is an idiosyncratic signal process
when it is measurable for `𝓘 ⊠ 𝒯` and:

1. *(negligible influence of private signals)* for `λ`-almost every agent `i` there is a measurable
   set `Aᵢ` of agents with `λ(Aᵢ) = 1` such that `F(j, t) = F(j, t')` for every `j ∈ Aᵢ` and all
   profiles `t`, `t'` that agree off `i`, that is, `F(j, (t₋ᵢ, tᵢ)) = F(j, (t₋ᵢ, t'ᵢ))` for every
   profile `t` and every signal `t'ᵢ`;
2. *(conditional independence)* for every state `s`, `F` is essentially pairwise independent on
   `(I × T, 𝓘 ⊠ 𝒯, λ ⊠ Pᵀ_s)`: for `λ`-almost every `i`, the derived signals `F(i, ·)` and
   `F(j, ·)` are independent under `Pᵀ_s` for `λ`-almost every `j` (`IsEssPairwiseIndep`).

Condition 2 is the source's "essentially pairwise independent conditioned on the state". Since the
profiles agreeing with `t` off `i` are exactly the profiles `(t₋ᵢ, t'ᵢ)`, the formulation of
condition 1 with two profiles is the source's.

Source: Y. Sun and N. C. Yannelis, *Perfect competition in asymmetric information economies:
compatibility of efficiency and incentives*, Journal of Economic Theory 134 (2007), 175–194,
read in the published version hosted by the author, Section 3.2 (Definition 4, p. 181) and the
Appendix (Definition 7, p. 190, with essential pairwise independence as in Lemma 1,
pp. 189–190). -/
public structure IsIdiosyncraticSignalProcess [Fintype S] [DiscreteMeasurableSpace S]
    [Fintype T₀] [Fintype G] [DiscreteMeasurableSpace G]
    (lam : Measure I) (sig : T → I → T₀) (P : Measure (S × T))
    (mW : MeasurableSpace (I × T)) (Q : S → Measure[mW] (I × T)) (F : I × T → G) : Prop where
  /-- The data form the setting of an idiosyncratic signal process. -/
  isSignalSetting : IsSignalSetting lam sig P mW Q
  /-- The process is measurable for the extension σ-algebra. -/
  measurable : Measurable[mW] F
  /-- One agent's private signal changes the derived signals of only a null set of agents. -/
  negligibleInfluence : ∀ᵐ i ∂lam, ∃ A : Set I, MeasurableSet A ∧ lam A = 1 ∧
    ∀ j ∈ A, ∀ t t' : T, (∀ k, k ≠ i → sig t k = sig t' k) → F (j, t) = F (j, t')
  /-- The process is essentially pairwise independent conditioned on every state. -/
  isEssPairwiseIndep : ∀ s, IsEssPairwiseIndep (stateProfileLaw P s) lam fun i t => F (i, t)

/-- **The conditional profile distributions are probability measures.** If `P` is a probability
measure on `S × T` that gives the state `s` positive probability, the conditional distribution of
the profile given `s` is a probability measure. -/
public theorem isProbabilityMeasure_stateProfileLaw
    {P : Measure (S × T)} [IsProbabilityMeasure P] {s : S} (hs : P (Prod.fst ⁻¹' {s}) ≠ 0) :
    IsProbabilityMeasure (stateProfileLaw P s) := by
  have := cond_isProbabilityMeasure (μ := P) hs
  unfold stateProfileLaw
  infer_instance

omit [MeasurableSpace T] in
/-- **Agents' own signals have negligible influence.** Let `λ` be an atomless probability measure
on an agent space whose singletons are measurable. For every agent `i`, the set `Aᵢ = I \ {i}` is
measurable with `λ(Aᵢ) = 1`, and for every `j ∈ Aᵢ` the signal `tⱼ` agrees for all profiles `t`,
`t'` that agree off `i`. Thus the process `F(i, t) = tᵢ` satisfies condition 1 of an idiosyncratic
signal process, at every agent.

Source: Y. Sun and N. C. Yannelis, *Perfect competition in asymmetric information economies:
compatibility of efficiency and incentives*, Journal of Economic Theory 134 (2007), 175–194,
read in the published version hosted by the author, Section 3.2, Remark 1 (p. 181). -/
public theorem negligibleInfluence_signal [MeasurableSingletonClass I] {lam : Measure I}
    [IsProbabilityMeasure lam] (hlam : IsAtomless lam) (sig : T → I → T₀) (i : I) :
    ∃ A : Set I, MeasurableSet A ∧ lam A = 1 ∧
      ∀ j ∈ A, ∀ t t' : T, (∀ k, k ≠ i → sig t k = sig t' k) → sig t j = sig t' j := by
  have := hlam.nullSingletonClass
  refine ⟨{i}ᶜ, (measurableSet_singleton i).compl, ?_, fun j hj t t' h => h j hj⟩
  rw [prob_compl_eq_one_sub (measurableSet_singleton i), measure_singleton, tsub_zero]

end

end Domains.Economics.IdiosyncraticSignalProcess
