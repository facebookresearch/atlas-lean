/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Independence.FubiniExtension
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace WantedExt.Economics.RandomFullMatchingIndependentInTypesWanted

def IsFullMatching (I : Type*) (φ : I → I) : Prop :=
  Function.Bijective φ ∧ ∀ i, φ i ≠ i ∧ φ (φ i) = i

def IsRandomFullMatching (I Ω : Type*) [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) (P : Measure Ω) (mW : MeasurableSpace (I × Ω))
    (K : ℕ) (α : I → Fin K) (π : I × Ω → I) : Prop :=
  (∀ ω, IsFullMatching I (fun i => π (i, ω))) ∧
    Measurable[mW] (fun z : I × Ω => α (π z)) ∧
    ∀ᵐ i ∂μ, HasLaw (fun ω : Ω => α (π (i, ω))) (μ.map α) P

/-- **Random full matching independent in types.** Let `(I × Ω, mW, Q)` be a Fubini
extension of the agent probability space `(I, μ)` and sample probability space `(Ω, P)`.
The hypothesis `hμ` expresses atomlessness: every measurable set of positive measure
contains a measurable subset of strictly smaller positive measure. Let `α : I → Fin K`
be measurable, with `1 ≤ K` making the finite type set nonempty. Here `Fin K` labels
the source's types `{1, …, K}`; put `I_k = {i | α i = k}`, `p_k = μ I_k` and
`p = μ.map α`.

A full matching is a bijection with no fixed points that is an involution. A random
full matching `π : I × Ω → I` has a full matching section for every `ω`, its type
process `g = α ∘ π` is measurable for the extension σ-algebra `mW`, and for `μ`-almost
every `i`, `g_i` has law `p`. Thus, for each type `k`, the probability that agent `i`
is matched to type `k` is `p_k`, by `HasLaw.measure_eq`. It is independent in types
when `g` is essentially pairwise independent under `P`, indexed by `μ`.

The wanted data is the predicate on supplied maps `π`, specified by equality to the
conjunction of random full matching and essential pairwise independence. It does
not select a matching or assert that any matching exists.

Source: D. Duffie and Y. Sun, "Existence of independent random matching",
The Annals of Applied Probability 17(1):386–419, 2007,
https://doi.org/10.1214/105051606000000673, Section 2.1 (Definitions 2.1 and 2.2,
footnote 8) and Section 2.2 (Definition 2.3). Theorem 2.4, concerning existence on
a specially constructed hyperfinite agent space with Loeb measures, is not stated here. -/
def_wanted randomFullMatchingIndependentInTypes
    (I Ω : Type*) [MeasurableSpace I] [MeasurableSpace Ω]
    (μ : Measure I) [IsProbabilityMeasure μ]
    (hμ : ∀ s, MeasurableSet s → 0 < μ s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < μ s)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (mW : MeasurableSpace (I × Ω)) (Q : Measure[mW] (I × Ω))
    (hQ : IsFubiniExtension μ P mW Q)
    (K : ℕ) (hK : 1 ≤ K) (α : I → Fin K) (hα : Measurable α) :
    { r : (I × Ω → I) → Prop //
      r = fun π => IsRandomFullMatching I Ω μ P mW K α π ∧
        IsEssPairwiseIndep P μ (fun i ω => α (π (i, ω))) }

end WantedExt.Economics.RandomFullMatchingIndependentInTypesWanted
