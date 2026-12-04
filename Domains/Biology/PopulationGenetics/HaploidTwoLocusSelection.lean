/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CoordinationReplicator
public import Domains.Biology.PopulationGenetics.Selection

/-!
# Haploid two-locus selection in linkage equilibrium

A haploid population carries alleles `i ∈ M` at a first locus and `j ∈ N` at a second locus,
`M` and `N` finite; an individual is a haplotype `(i, j)`, which has fitness `B i j`. One
generation of haploid selection maps the haplotype frequencies `P : M × N → ℝ` to
`P'(i, j) = P(i, j) B i j / ∑ P(k, l) B k l` (`selectHaplotypes`, which is
`MathlibExt.Biology.PopulationGenetics.Selection.select` with fitness `(i, j) ↦ B i j`). In
linkage equilibrium the haplotype frequencies are the products `P(i, j) = xᵢ yⱼ` of the allele
frequencies `x` at the first locus and `y` at the second (`linkageEquilibrium`).

The model of Mehta, Panageas and Piliouras (2015, Sections 1 and 3), after Chastain, Livnat,
Papadimitriou and Vazirani, follows the allele frequencies of a population that stays in linkage
equilibrium. One generation of it (`alleleUpdate`) lets selection act on the linkage-equilibrium
haplotype frequencies of the current allele frequencies and takes the marginals of the selected
haplotype frequencies as the new allele frequencies. This update is the discrete replicator dynamics
`MathlibExt.GameTheory.CoordinationReplicator.replicatorMap B` of the coordination game `(B, B)`,
in which the two loci are the players, alleles are their strategies and both receive the
haplotype fitness (`alleleUpdate_eq_replicatorMap`):

  `x'ᵢ = xᵢ (B y)ᵢ / xᵀ B y`,   `y'ⱼ = yⱼ (xᵀ B)ⱼ / xᵀ B y`.

The source writes weak selection as fitnesses `B = 𝟙 + ε C`, all of them in `[1 - s, 1 + s]` with
`s < 1`.

## Main definitions

* `linkageEquilibrium z`: haplotype frequencies `(i, j) ↦ xᵢ yⱼ` of allele frequencies
  `z = (x, y)`.
* `alleleFreqs P`: the allele frequencies at the two loci, the marginals of `P`.
* `selectHaplotypes B P`: one generation of haploid selection with haplotype fitnesses `B`.
* `alleleUpdate B z`: the allele frequencies after selection from linkage equilibrium.

## References

* R. Mehta, I. Panageas and G. Piliouras, *Natural selection as an inhibitor of genetic
  diversity: multiplicative weights updates algorithm and a conjecture of haploid genetics*,
  Proceedings of ITCS 2015, ACM (2015), 73, doi:10.1145/2688073.2688118; numbering of
  arXiv:1408.6270v3: Section 1 and Section 3, equations (3) and (4).
* E. Chastain, A. Livnat, C. Papadimitriou and U. Vazirani, *Algorithms, games, and evolution*,
  Proc. Natl. Acad. Sci. USA 111 (2014), 10620–10623.
-/

@[expose] public section

open Finset Convexity
open scoped Matrix

namespace Domains.Biology.PopulationGenetics.HaploidTwoLocusSelection

open MathlibExt.GameTheory.CoordinationReplicator

variable {M N : Type*} [Fintype M] [Fintype N]

/-- **Linkage equilibrium.** The haplotype frequencies `(i, j) ↦ xᵢ yⱼ` of a haploid two-locus
population whose allele frequencies are `x` at the first locus and `y` at the second, when the two
loci are in linkage equilibrium. -/
def linkageEquilibrium (z : (M → ℝ) × (N → ℝ)) : M × N → ℝ :=
  fun g => z.1 g.1 * z.2 g.2

/-- **Allele frequencies of haplotype frequencies.** The allele frequencies at the two loci of a
haploid two-locus population with haplotype frequencies `P`: the marginals `∑ⱼ P(i, j)` and
`∑ᵢ P(i, j)`. -/
def alleleFreqs (P : M × N → ℝ) : (M → ℝ) × (N → ℝ) :=
  (fun i => ∑ j, P (i, j), fun j => ∑ i, P (i, j))

/-- **Haploid two-locus selection.** One generation of haploid selection on the haplotype
frequencies `P` with haplotype fitnesses `B`: `P'(i, j) = P(i, j) B i j / ∑ P(k, l) B k l`
(`MathlibExt.Biology.PopulationGenetics.Selection.select` with fitness `(i, j) ↦ B i j`). -/
noncomputable def selectHaplotypes (B : Matrix M N ℝ) (P : M × N → ℝ) : M × N → ℝ :=
  MathlibExt.Biology.PopulationGenetics.Selection.select P fun g => B g.1 g.2

/-- **Allele-frequency update in linkage equilibrium** (Mehta, Panageas and Piliouras 2015,
Section 3). The allele frequencies after one generation of haploid selection with haplotype
fitnesses `B`, starting from the linkage-equilibrium haplotype frequencies of the allele
frequencies `z = (x, y)`. -/
noncomputable def alleleUpdate (B : Matrix M N ℝ) (z : (M → ℝ) × (N → ℝ)) :
    (M → ℝ) × (N → ℝ) :=
  alleleFreqs (selectHaplotypes B (linkageEquilibrium z))

-- The mean fitness of linkage-equilibrium haplotype frequencies is the common payoff `xᵀ B y`.
theorem meanFitness_linkageEquilibrium (B : Matrix M N ℝ) (z : (M → ℝ) × (N → ℝ)) :
    MathlibExt.Biology.PopulationGenetics.Selection.meanFitness (linkageEquilibrium z)
        (fun g => B g.1 g.2) = payoff B z := by
  simp only [MathlibExt.Biology.PopulationGenetics.Selection.meanFitness, linkageEquilibrium,
    payoff, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

-- The allele-frequency update in linkage equilibrium is the discrete replicator dynamics of the
-- coordination game `(B, B)` (Mehta, Panageas and Piliouras 2015, equations (3) and (4)).
theorem alleleUpdate_eq_replicatorMap (B : Matrix M N ℝ) :
    alleleUpdate B = replicatorMap B := by
  funext z
  simp only [alleleUpdate, alleleFreqs, selectHaplotypes,
    MathlibExt.Biology.PopulationGenetics.Selection.select, meanFitness_linkageEquilibrium,
    replicatorMap, linkageEquilibrium]
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp only [← Finset.sum_div, Matrix.mulVec, dotProduct, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [← Finset.sum_div, Matrix.vecMul, dotProduct, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

-- In linkage equilibrium, the marginals of the haplotype frequencies of a pair of mixed
-- strategies are the allele frequencies themselves.
theorem alleleFreqs_linkageEquilibrium (w : StdSimplex ℝ M × StdSimplex ℝ N) :
    alleleFreqs (linkageEquilibrium (profileVec w)) = profileVec w := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · simp [alleleFreqs, linkageEquilibrium, ← Finset.mul_sum]
  · simp [alleleFreqs, linkageEquilibrium, ← Finset.sum_mul]

end Domains.Biology.PopulationGenetics.HaploidTwoLocusSelection
