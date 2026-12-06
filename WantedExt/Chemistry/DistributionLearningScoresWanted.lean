/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.Cheminformatics.DistributionLearningScores

@[expose] public section

open MeasureTheory ProbabilityTheory
open Domains.Chemistry.Cheminformatics.DistributionLearningScores

namespace Domains.Chemistry.Cheminformatics.DistributionLearningScoresWanted

/-- **GuacaMol distribution-learning protocols.** With a positive quota `N`, three separate
runs score valid parses per draw, distinct canonical molecules per valid parse, and molecules
outside the reference per distinct molecule. `parse` incorporates canonicalization: `none`
means invalid and `some m` identifies the canonical molecule. The finite reference `T` is
processed ChEMBL in the benchmark, regardless of the generator's training set. Each run has
its own observations and stopping condition; an unfinished run has no score. Completed scores
are in `[0,1]`, and completed uniqueness is at least `1/N`.

Independent measurable draws from a fixed law `ν` complete uniqueness almost surely when
validity has positive probability, and complete novelty when at least `N` measurable molecular
fibers have positive probabilities. Measurability of the relevant events is explicit; no
finiteness of the entire molecular space is needed. A dependent stream
may repeat one valid molecule forever, leaving novelty undefined for `N ≥ 2`.

For independent uniform draws from a finite valid reference library `γ` of size `M ≥ N ≥ 2`,
successive draws agree with probability `1/M`, uniqueness is below one with probability at
least `1/M`, and completed novelty is zero. Here `some` is the parser and `Finset.univ` the
reference, an exact instance in which inputs are already canonical valid molecules.

Source: N. Brown, M. Fiscato, M. H. S. Segler and A. C. Vaucher, *GuacaMol: Benchmarking
Models for de Novo Molecular Design*, J. Chem. Inf. Model. 59 (2019), 1096–1108,
Appendix §8.2, distribution-learning implementation details;
DOI: 10.1021/acs.jcim.8b00839, arXiv:1811.09621v2. The almost-sure refinements use the
second Borel–Cantelli lemma, `ProbabilityTheory.measure_limsup_eq_one`. -/
theorem_wanted distributionLearningScores_spec {α β : Type*} [MeasurableSpace α]
    [DecidableEq β] (N : ℕ) (hN : 0 < N) (parse : α → Option β) (T : Finset β) :
    (∀ xsV : List α,
      (validityScore N parse xsV = none ↔ xsV.length < N) ∧
      (N ≤ xsV.length → validityScore N parse xsV =
        some ((((xsV.take N).filterMap parse).length : ℚ) / N)) ∧
      (∀ q : ℚ, validityScore N parse xsV = some q → q ∈ Set.Icc 0 1)) ∧
    (∀ xsU : List α,
      (uniquenessScore N parse xsU = none ↔ (xsU.filterMap parse).length < N) ∧
      (N ≤ (xsU.filterMap parse).length →
        1 ≤ ((xsU.filterMap parse).take N).toFinset.card ∧
        uniquenessScore N parse xsU =
          some ((((xsU.filterMap parse).take N).toFinset.card : ℚ) / N)) ∧
      (∀ q : ℚ, uniquenessScore N parse xsU = some q →
        q ∈ Set.Icc 0 1 ∧ 1 / (N : ℚ) ≤ q)) ∧
    (∀ xsW : List α,
      (noveltyScore N parse T xsW = none ↔ (xsW.filterMap parse).toFinset.card < N) ∧
      (N ≤ (xsW.filterMap parse).toFinset.card → noveltyScore N parse T xsW =
        some ((((((xsW.filterMap parse).eraseDups).take N).toFinset \ T).card : ℚ) / N)) ∧
      (∀ q : ℚ, noveltyScore N parse T xsW = some q → q ∈ Set.Icc 0 1)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → α) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
      (ν : Measure α) (hlaw : ∀ i, μ.map (X i) = ν)
      (hs : MeasurableSet {x | (parse x).isSome})
      (hp : 0 < ν {x | (parse x).isSome}),
      ∀ᵐ ω ∂μ, ∃ k,
        (uniquenessScore N parse ((List.range k).map (fun i ↦ X i ω))).isSome) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → α) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
      (ν : Measure α) (hlaw : ∀ i, μ.map (X i) = ν)
      (B : Finset β) (hs : ∀ m ∈ B, MeasurableSet {x | parse x = some m})
      (hp : ∀ m ∈ B, 0 < ν {x | parse x = some m})
      (hc : N ≤ B.card),
      ∀ᵐ ω ∂μ, ∃ k,
        (noveltyScore N parse T ((List.range k).map (fun i ↦ X i ω))).isSome) ∧
    (∀ (m : β) (hN₂ : 2 ≤ N) (k : ℕ),
      noveltyScore N some T (List.replicate k m) = none) ∧
    (∀ {γ Ω : Type*} [Fintype γ] [Nonempty γ] [DecidableEq γ]
      [MeasurableSpace γ] [MeasurableSingletonClass γ] [MeasurableSpace Ω]
      (μ : Measure Ω) [IsProbabilityMeasure μ] (hN₂ : 2 ≤ N)
      (hM : N ≤ Fintype.card γ) (X : ℕ → Ω → γ)
      (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
      (hu : ∀ i (m : γ), μ (X i ⁻¹' {m}) = (Fintype.card γ : ENNReal)⁻¹),
      (∀ i, μ {ω | X (i + 1) ω = X i ω} = (Fintype.card γ : ENNReal)⁻¹) ∧
      ((Fintype.card γ : ENNReal)⁻¹ ≤
        μ {ω | ∃ q < (1 : ℚ), uniquenessScore N some
          (List.ofFn (fun i : Fin N ↦ X i ω)) = some q}) ∧
      (∀ (ω : Ω) (k : ℕ) (q : ℚ), noveltyScore N some Finset.univ
        ((List.range k).map (fun i ↦ X i ω)) = some q → q = 0))

end Domains.Chemistry.Cheminformatics.DistributionLearningScoresWanted
