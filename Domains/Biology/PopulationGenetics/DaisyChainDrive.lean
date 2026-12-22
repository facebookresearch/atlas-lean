/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2

/-!
# Daisy-chain drive inheritance model

A daisy-chain gene drive spreads a cargo element through a population of diploid organisms by a
linear chain of unlinked loci, the element at each locus driving the next one down the chain. This
module states the germline and fitness model of Noble, Min, Olejarz et al.: the genotype
conversion rules at a cut locus, the gamete probabilities they produce, the multilocus haplotype
probabilities, and the fitness of a genotype.
-/

namespace Domains.Biology.PopulationGenetics.DaisyChainDrive

/-- **Allele at a locus of a daisy-chain drive.** Each locus carries the wild type `W`, the daisy
drive element `D`, or an allele `R` resistant to cutting by the element at the next locus up the
chain.

Source: C. Noble, J. Min, J. Olejarz et al., "Daisy-chain gene drives for the alteration of local
populations", *Proceedings of the National Academy of Sciences* 116 (2019), 8275–8282,
https://doi.org/10.1073/pnas.1716358116, "Design and Modeling". -/
public inductive Allele
  /-- The wild-type allele `W`. -/
  | W
  /-- The daisy-drive element `D`. -/
  | D
  /-- The allele `R` resistant to drive-mediated cutting. -/
  | R
  deriving DecidableEq, Repr

/-- The three alleles of a locus: wild type, drive element and resistant allele. -/
public instance : Fintype Allele where
  elems := {Allele.W, Allele.D, Allele.R}
  complete a := by cases a <;> decide

/-- **Daisy-chain drive inheritance model.** The chain has $n + 1$ unlinked loci
$0, 1, \dots, n$: the element at locus $k + 1$ cuts the wild-type allele at locus $k$, locus $n$
(the base) is cut by nothing, and locus $0$ carries the cargo. A diploid's genotype at a locus is
an unordered pair of alleles (`Sym2 Allele`), and its multilocus genotype assigns one to each
locus. A locus is *driven* in a given individual when the next locus up the chain carries a drive
allele in that individual; the base is never driven.

With homologous repair probability $H$ and dominant fitness costs $c_k \in [0, 1]$ of the element
at locus $k$, the model says:

* **Mendelian segregation.** `mendelian` is the fraction of the two alleles of a genotype that
  equal a given allele: `mendelian s(a, b) x` is $1$ for $x = a = b$, $1/2$ when exactly one of
  $a$, $b$ is $x$, and $0$ otherwise.
* **Germline conversion.** `conversion driven g g'` is the probability that the genotype $g$
  becomes $g'$ before segregation. An undriven locus is unchanged, and so are the genotypes $DD$,
  $DR$ and $RR$ at a driven locus. At a driven locus, $WW$ and $WR$ become $RR$, and $WD$ becomes
  $DD$ with probability $H$ and $DR$ with probability $1 - H$ (a cut repaired by homologous repair
  copies the drive allele, and end joining makes a new resistant allele).
* **Gamete probabilities.** `gamete driven g a` is the probability that a parent of genotype $g$
  transmits the allele $a$ at that locus: Mendelian segregation of the converted genotype,
  $\sum_{g'} \text{conversion}(driven, g, g')\,\text{mendelian}(g', a)$. In particular a driven
  $WD$ transmits $D$ with probability $(1 + H)/2$, $R$ with probability $(1 - H)/2$, and $W$ with
  probability $0$.
* **Haplotype probabilities.** The loci being unlinked, `haplotype G h` is the probability that a
  parent of multilocus genotype $G$ produces the haplotype $h$: the product over the loci of the
  gamete probabilities, each with the conversion rule switched on exactly at the driven loci.
* **Fitness.** `fitness G` is the relative fitness of an individual of genotype $G$: resistance at
  the cargo locus is dominant lethal, so the fitness is $0$ when an $R$ allele sits at locus $0$;
  otherwise the costs act independently and the fitness is
  $\prod_k (1 - c_k)^{[\text{locus } k \text{ carries } D]}$. Resistance is neutral at every other
  locus.

The source's claims beyond the statement above. "No element can drive itself (Fig. 1C). The
bottom element is lost from the population over time, causing the next element to cease driving
and be lost in turn. This process continues along the chain until, eventually, the population
returns to its wild-type state (Fig. 1B)." (C. Noble, J. Min, J. Olejarz et al.,
*Proceedings of the National Academy of Sciences* 116 (2019), 8275–8282, "Design and Modeling",
first paragraph.)

Source: C. Noble, J. Min, J. Olejarz et al., "Daisy-chain gene drives for the alteration of local
populations", *Proceedings of the National Academy of Sciences* 116 (2019), 8275–8282,
https://doi.org/10.1073/pnas.1716358116, "Design and Modeling" (the germline assumptions
(i)–(iii), the genotype conversion rules, the gamete probabilities $(1 \pm H)/2$, the
independence of the loci, and the fitness model) and SI Appendix, sections 1 and 2. -/
@[expose] public def IsDaisyChainDrive (n : ℕ) (H : ℝ) (c : Fin (n + 1) → ℝ)
    (mendelian : Sym2 Allele → Allele → ℝ)
    (conversion : Bool → Sym2 Allele → Sym2 Allele → ℝ)
    (gamete : Bool → Sym2 Allele → Allele → ℝ)
    (haplotype : (Fin (n + 1) → Sym2 Allele) → (Fin (n + 1) → Allele) → ℝ)
    (fitness : (Fin (n + 1) → Sym2 Allele) → ℝ) : Prop :=
  H ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ k, c k ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ a b x, mendelian s(a, b) x = (if a = x then 1 / 2 else 0) + (if b = x then 1 / 2 else 0)) ∧
    (∀ g g', conversion false g g' = if g' = g then 1 else 0) ∧
    (∀ g', conversion true s(Allele.W, Allele.W) g' =
      if g' = s(Allele.R, Allele.R) then 1 else 0) ∧
    (∀ g', conversion true s(Allele.W, Allele.R) g' =
      if g' = s(Allele.R, Allele.R) then 1 else 0) ∧
    (∀ g', conversion true s(Allele.W, Allele.D) g' =
      (if g' = s(Allele.D, Allele.D) then H else 0) +
        (if g' = s(Allele.D, Allele.R) then 1 - H else 0)) ∧
    (∀ g ∈ ({s(Allele.D, Allele.D), s(Allele.D, Allele.R), s(Allele.R, Allele.R)} :
        Set (Sym2 Allele)), ∀ g', conversion true g g' = if g' = g then 1 else 0) ∧
    (∀ driven g a, gamete driven g a = ∑ g' : Sym2 Allele,
      conversion driven g g' * mendelian g' a) ∧
    (∀ G h, haplotype G h = ∏ k : Fin (n + 1),
      gamete (if hk : (k : ℕ) + 1 < n + 1 then decide (Allele.D ∈ G ⟨(k : ℕ) + 1, hk⟩) else false)
        (G k) (h k)) ∧
    ∀ G, fitness G = if Allele.R ∈ G 0 then 0 else
      ∏ k : Fin (n + 1), if Allele.D ∈ G k then 1 - c k else 1

end Domains.Biology.PopulationGenetics.DaisyChainDrive
