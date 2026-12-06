/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.FStatistics
public import Domains.Biology.PopulationGenetics.Coalescent.GenealogicalFStatistics

/-! # Genealogical interpretation of the f4 statistic -/

@[expose] public section

namespace WantedExt.Biology.GenealogicalFStatisticsWanted

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open Domains.Biology.PopulationGenetics.Coalescent.GenealogicalFStatistics

/-- Ralph's genealogical interpretation of `f4`, in the finite chromosome-generation
formulation: fix the pedigree and ancestral recombination graph, encoded by `inh`, and let
only the mutations be random. Each `a : A` represents one ancestral chromosome-generation;
`L` is the nonempty finite set of genotyped sites, with `G = |L|`. The four finite sample
sets are nonempty. The hypothesis `hN` gives independent Poisson mutation counts with
site-dependent rate `μ`, including their almost-everywhere measurability. The probability
measure and finite Poisson model ensure that the expectations and variances are finite.

The three conclusions are (I) the inheritance-fraction expectation, (II) its equivalent
quartet internal-branch expectation, and (II) the quartet variance bound. The nested-or-disjoint
condition `hTree` makes `internalBranchLength` the internal length in generations of the
specified unrooted quartet topology, zero for the other topologies. No population model is
assumed.

`infiniteSitesF4` reuses Patterson's `f4` against the mutation point measure scaled by `1/G`:
each mutation contributes the product of the inheritance-frequency differences at its fresh
site. This is the infinite-sites mutation-integral formulation. For counts with at most one
mutation per genotyped site, `infiniteSitesF4_eq_sum_alleleFreq` identifies it with the literal
per-site allele-frequency formula; that condition is not imposed on finite Poisson counts.

Thus the mean is the mutation-weighted excess of `xu|yv` over `xv|yu` internal length, and
is zero if the two total weighted lengths agree. The displayed variance bound is of order
`1/G` when the quartet-averaged mutation-weighted length per site stays bounded as `G` varies.

Source: Peter L. Ralph, "An empirical approach to demographic inference with genomic data",
Theoretical Population Biology 127 (2019), 91–101,
https://doi.org/10.1016/j.tpb.2019.03.005; arXiv:1505.05816,
https://doi.org/10.48550/arXiv.1505.05816, Theorem 1 and the formal calculus of mutations
on the ancestral recombination graph, Lemmas 1–3. -/
public theorem_wanted genealogical_interpretation_infiniteSitesF4
    {S A L Ω : Type*} [Fintype A] [Fintype L] [Nonempty L]
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (inh : S → A → L → Prop) [∀ x a ℓ, Decidable (inh x a ℓ)]
    (hTree : ∀ ℓ a b, (∀ x, inh x a ℓ → inh x b ℓ) ∨
      (∀ x, inh x b ℓ → inh x a ℓ) ∨ ∀ x, inh x a ℓ → ¬inh x b ℓ)
    (N : Ω → A × L → ℕ) (μ : L → ℝ≥0)
    (hN : HasLaw N (Measure.pi fun i : A × L => poissonMeasure (μ i.2)) P)
    (X Y U V : Finset S)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hU : U.Nonempty) (hV : V.Nonempty) :
    (∫ ω, infiniteSitesF4 inh (N ω) X Y U V ∂P) =
        (Fintype.card L : ℝ)⁻¹ * ∑ ℓ, ∑ a, (μ ℓ : ℝ) *
          ((inheritedFraction inh X a ℓ - inheritedFraction inh Y a ℓ) *
            (inheritedFraction inh U a ℓ - inheritedFraction inh V a ℓ)) ∧
      (∫ ω, infiniteSitesF4 inh (N ω) X Y U V ∂P) =
        ((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V,
          (Fintype.card L : ℝ)⁻¹ * ∑ ℓ, (μ ℓ : ℝ) *
            ((internalBranchLength inh x u y v ℓ : ℝ) - internalBranchLength inh x v y u ℓ) ∧
      Var[fun ω => infiniteSitesF4 inh (N ω) X Y U V; P] ≤
        ((#X : ℝ) * #Y * #U * #V)⁻¹ * ∑ x ∈ X, ∑ y ∈ Y, ∑ u ∈ U, ∑ v ∈ V,
          ((Fintype.card L : ℝ) ^ 2)⁻¹ * ∑ ℓ, (μ ℓ : ℝ) *
            ((internalBranchLength inh x u y v ℓ : ℝ) + internalBranchLength inh x v y u ℓ)

end WantedExt.Biology.GenealogicalFStatisticsWanted
