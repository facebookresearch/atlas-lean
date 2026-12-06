/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.PhyCBranchLengthWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

/-- Number of mutation events landing in the branch subset `R`, counting repeated landings. -/
def mutationCount {B : Type*} [DecidableEq B] {n : ℕ}
    (R : Finset B) (landing : Fin n → B) : ℕ :=
  (Finset.univ.filter fun i => landing i ∈ R).card

/-- One-sided PhyC p-value: null probability of at least `x` resistant mutation events. -/
noncomputable def phycPValue {Ω B : Type*} [MeasurableSpace Ω] [DecidableEq B]
    (P : Measure Ω) (R : Finset B) {n : ℕ} (landing : Fin n → Ω → B) (x : ℕ) : ℝ :=
  P.real {ω | x ≤ mutationCount R (fun i => landing i ω)}

/-- **PhyC branch-length null.** Fix a reconstructed rooted phylogeny of clonal isolates and
its ancestral phenotype labels. The tree is represented here by its finite nonempty branch
type `B`, positive lengths `ℓ`, and partition into resistant `R` and sensitive `S` branches;
these are the tree data used by the null model. For a target nucleotide site, gene or
intergenic region, `observed` records `x` resistant and `y` sensitive mutation events.

Independently redistribute these `n = x + y` events, with replacement, so that each event
lands on branch `b` with probability `ℓ b / L`, where `L = ∑ b, ℓ b`. The resistant event
count then has binomial law with parameters `n` and `L_R / L`, where `L_R = ∑ b ∈ R, ℓ b`.
The one-sided p-value is the upper-tail probability of at least the observed `x` resistant
events, equivalently the same tail of this binomial law. Small p-values are used to infer
positive selection associated with the phenotype.

Finiteness, nonemptiness, measurable branch singletons and measurable landing variables
make the finite-tree probability model explicit. Either phenotype subset may be empty,
and `n = 0` is allowed.

Source: M. R. Farhat, B. J. Shapiro, K. J. Kieser, et al., "Genomic analysis identifies
targets of convergent positive selection in drug-resistant Mycobacterium tuberculosis",
Nature Genetics 45 (2013), 1183–1189, Results (PhyC test),
https://doi.org/10.1038/ng.2747. -/
theorem_wanted phyc_branch_length_null {Ω B : Type*} [MeasurableSpace Ω]
    [Fintype B] [Nonempty B] [DecidableEq B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℓ : B → ℝ) (hℓ : ∀ b, 0 < ℓ b) (R S : Finset B)
    (hpartition : Disjoint R S ∧ R ∪ S = Finset.univ)
    (x y : ℕ) (observed : Fin (x + y) → B)
    (hobservedR : mutationCount R observed = x)
    (hobservedS : mutationCount S observed = y)
    (landing : Fin (x + y) → Ω → B)
    (hmeasurable : ∀ i, Measurable (landing i))
    (hindependent : iIndepFun landing P)
    (hlanding : ∀ i b, P.real {ω | landing i ω = b} = ℓ b / ∑ c, ℓ c) :
    ∃ p : unitInterval, (p : ℝ) = (∑ b ∈ R, ℓ b) / (∑ b, ℓ b) ∧
      HasLaw (fun ω => mutationCount R (fun i => landing i ω))
        (binomial (x + y) p) P ∧
      phycPValue P R landing x = (binomial (x + y) p).real {k | x ≤ k}

end WantedExt.Biology.PhyCBranchLengthWanted
