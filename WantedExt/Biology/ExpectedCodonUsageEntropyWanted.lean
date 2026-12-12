/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.CodonUsageEntropyDeficit
public import MathlibExt.Probability.Distributions.Dirichlet
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Expected codon-usage entropy under uniform Dirichlet extensions
-/

@[expose] public section

namespace WantedExt.Biology.ExpectedCodonUsageEntropyWanted

open MeasureTheory ProbabilityTheory
open Chemistry.FiniteEnsembles (shannonEntropy)
open Domains.Biology.Omics.CodonUsageEntropyDeficit (entropyDeficit)
open scoped BigOperators

/-- **Expected codon-usage entropy under uniform Dirichlet extensions.** Let `α` be the
amino-acid partition of a finite codon set `s`, let `β ≤ α` refine it, and let `q` be positive
amino-acid weights summing to one. Under the probability measure `μ`, the random codon
weights `P` are almost surely a distribution extending `q`. Independently across atoms `A`,
the normalized within-atom vector has the all-ones Dirichlet law. `HasLaw` includes almost
everywhere measurability. The bijections `e A` enumerate every codon in `A` by
`Fin (n A + 1)`; thus `n A + 1 = |A|`, including singleton atoms with `n A = 0`.

Let `r` aggregate codon weights over the atoms of `β`, let
`C = ∑ A, q A * harmonic |A|`,
`R = ∑ A, (q A / |A|) * ∑ B ⊆ A, |B| * harmonic |B|`, and
`U = ∑ A, q A * log (entropyDeficit.atomCount β A)`.
The expected conditional entropy is `C - R`, the expected partition entropy is
`shannonEntropy q + C - R`, and the expected entropy deficit is `U - C + R`.
For the discrete partition `β = ⊥`, the expected deficit is
`∑ A, q A * (log |A| - harmonic |A| + 1)`.
All entropies use natural logarithms and are measured in nats. The deficit uses the existing
uniform extension over `β`-atoms, and `atomCount` counts those atoms, not codons.

Source: A. Hart and S. Martínez, "An entropy-based technique for classifying bacterial
chromosomes according to synonymous codon usage", arXiv:1510.04180 (2015), Section 3,
Theorem 2 and Corollary 3. https://doi.org/10.48550/arXiv.1510.04180 -/
theorem_wanted expected_codon_usage_entropy
    {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]
    (s : Finset I) (α β : Finpartition s) (hβα : β ≤ α)
    (q : α.parts → ℝ) (hq : ∀ A, 0 < q A) (hq1 : ∑ A, q A = 1)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → I → ℝ)
    (hP : ∀ᵐ ω ∂μ,
      (∀ i ∈ s, 0 ≤ P ω i) ∧ (∑ i ∈ s, P ω i = 1) ∧
        ∀ A : α.parts, ∑ i ∈ A.1, P ω i = q A)
    (n : α.parts → ℕ) (e : ∀ A : α.parts, Fin (n A + 1) ≃ ↥A.1)
    (hdirichlet : ∀ A : α.parts,
      HasLaw (fun ω j => P ω (e A j).1 / q A)
        (dirichletMeasure (fun _ : Fin (n A + 1) => (1 : ℝ))) μ)
    (hindep : iIndepFun (fun (A : α.parts) ω j => P ω (e A j).1 / q A) μ) :
    let r : Ω → β.parts → ℝ := fun ω B => ∑ i ∈ B.1, P ω i
    let C : ℝ := ∑ A : α.parts, q A * (harmonic A.1.card : ℝ)
    let R : ℝ := ∑ A : α.parts, q A / (A.1.card : ℝ) *
      ∑ B : β.parts with B.1 ⊆ A.1, (B.1.card : ℝ) * (harmonic B.1.card : ℝ)
    let U : ℝ := ∑ A : α.parts, q A * Real.log (entropyDeficit.atomCount β A.1)
    (∫ ω, shannonEntropy (r ω) - shannonEntropy q ∂μ) = C - R ∧
    (∫ ω, shannonEntropy (r ω) ∂μ) = shannonEntropy q + C - R ∧
    (∫ ω, entropyDeficit α β q (r ω) ∂μ) = U - C + R ∧
    (β = ⊥ → (∫ ω, entropyDeficit α β q (r ω) ∂μ) =
      ∑ A : α.parts, q A * (Real.log (A.1.card : ℝ) - (harmonic A.1.card : ℝ) + 1))

end WantedExt.Biology.ExpectedCodonUsageEntropyWanted
