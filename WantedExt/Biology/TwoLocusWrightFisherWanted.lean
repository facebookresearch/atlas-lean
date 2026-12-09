/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Linkage
public import Domains.Biology.PopulationGenetics.Selection
public import MathlibExt.Probability.Distributions.Multinomial

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Linkage
open MathlibExt.Biology.PopulationGenetics.Selection
open scoped BigOperators

namespace WantedExt.Biology.TwoLocusWrightFisherWanted

/-- A census of `2 * N` haploid chromosomes; `true` denotes `P` and `false` denotes `Q`
at each locus, so the cells are `PP`, `PQ`, `QP` and `QQ`. -/
abbrev Census (N : ℕ) := {c : Bool × Bool → ℕ // ∑ g, c g = 2 * N}

/-- Chromosome frequencies at a census immediately after sampling. -/
noncomputable def censusFreq (N : ℕ) (c : Census N) (g : Bool × Bool) : ℝ :=
  (c.val g : ℝ) / (2 * N : ℕ)

/-- Two-locus haploid fitness, multiplicative between loci: allele `P` (`true`) has relative
fitness `1 + sj / 2` at the first locus and `1 + sk / 2` at the second, allele `Q` (`false`) has
`1 - sj / 2` and `1 - sk / 2`, and a chromosome's fitness is the product of its two locus
fitnesses. -/
noncomputable def haploidFitness (sj sk : ℝ) (g : Bool × Bool) : ℝ :=
  (if g.1 then 1 + sj / 2 else 1 - sj / 2) *
    (if g.2 then 1 + sk / 2 else 1 - sk / 2)

/-- Deterministic propagule frequencies after selection, then random mating and meiosis
with recombination rate `r`. -/
noncomputable def propagules (N : ℕ) (sj sk r : ℝ) (c : Census N) : Bool × Bool → ℝ :=
  recombine r (select (censusFreq N c) (haploidFitness sj sk))

/-- **Two-locus haploid Wright–Fisher chain with multiplicative selection.**
The probability law on census sequences starting at `c₀`, together with its defining
conditions. For a nonempty population of `2 * N` chromosomes, selection coefficients
in `(-2, 2)` and recombination rate in `[0, 1]`, selection followed by random mating and
meiosis gives the deterministic propagules and the displayed allele-frequency and
linkage-disequilibrium recursions, with positive mean fitness
`W = phij * phik + sj * sk * D`. The condition `0 < N` supplies the source's nonempty
population and makes the census-frequency denominator positive.

The next census is a multinomial sample of `2 * N` juveniles drawn with replacement
from the propagules. The joint-event identity specifies its conditional law given
the entire finite history, on histories of positive probability, using only the
latest census. It also holds on histories of probability zero. All census totals
are `2 * N` by their type.

Source: N. H. Barton and S. P. Otto, "Evolution of recombination due to random drift",
Genetics 169 (2005), 2353–2370, p. 2356 and Appendix A, pp. 2367–2368, equations (A1),
(A2a) and (A2b), https://doi.org/10.1534/genetics.104.032821.
See also J. Felsenstein, Genetics 78 (1974), 737–756, pp. 739, 744–746,
https://doi.org/10.1093/genetics/78.2.737; W. G. Hill and A. Robertson, Genetical Research
8 (1966), 269–294, pp. 271, 273, https://doi.org/10.1017/S0016672300010156. -/
public def_wanted twoLocusHaploidWrightFisherChain (N : ℕ) (sj sk r : ℝ) (hN : 0 < N)
    (hsj : -2 < sj ∧ sj < 2) (hsk : -2 < sk ∧ sk < 2) (hr : 0 ≤ r ∧ r ≤ 1)
    (c₀ : Census N) :
    {P : Measure (ℕ → Census N) //
      (∀ c : Census N,
        let x := censusFreq N c
        let pj := alleleFreqFst x true
        let qj := 1 - pj
        let pk := alleleFreqSnd x true
        let qk := 1 - pk
        let D := linkageDiseq x
        let phij := 1 + sj * (pj - qj) / 2
        let phik := 1 + sk * (pk - qk) / 2
        let W := phij * phik + sj * sk * D
        meanFitness x (haploidFitness sj sk) = W ∧
        0 < W ∧
        alleleFreqFst (propagules N sj sk r c) true =
          pj + (sj * pj * qj * phik + sk * (2 - phij) * D) / W ∧
        alleleFreqSnd (propagules N sj sk r c) true =
          pk + (sk * pk * qk * phij + sj * (2 - phik) * D) / W ∧
        linkageDiseq (propagules N sj sk r c) =
          (1 - r) * (1 - sj ^ 2 / 4) * (1 - sk ^ 2 / 4) * D / W ^ 2) ∧
      IsProbabilityMeasure P ∧
      P {ω | ω 0 = c₀} = 1 ∧
      ∃ (hp₀ : ∀ (c : Census N) (g : Bool × Bool), 0 ≤ propagules N sj sk r c g)
        (hp₁ : ∀ c : Census N, ∑ g, propagules N sj sk r c g = 1),
        ∀ (n : ℕ) (h : Fin (n + 1) → Census N) (y : Bool × Bool → ℕ),
          P {ω | (∀ i : Fin (n + 1), ω i.val = h i) ∧ (ω (n + 1)).val = y} =
            P {ω | ∀ i : Fin (n + 1), ω i.val = h i} *
              multinomial (2 * N) (propagules N sj sk r (h (Fin.last n)))
                (hp₀ (h (Fin.last n))) (hp₁ (h (Fin.last n))) y}

end WantedExt.Biology.TwoLocusWrightFisherWanted
