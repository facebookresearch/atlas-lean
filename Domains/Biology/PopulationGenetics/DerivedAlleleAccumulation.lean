/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoPopulationWrightFisher
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp

/-!
# The derived-allele accumulation ratio `R_{X/Y}`

Populations `X` and `Y` descend from a common ancestral population, and ancestral states are fixed
by an outgroup. At each variable site `i` of a class of sites, `d_{Xi}` of `n_{Xi}` sampled
chromosomes from `X` carry the derived allele, and `d_{Yi}` of `n_{Yi}` from `Y`. The statistic
`R_{X/Y} = L_{X¬Y} / L_{Y¬X}`, with `L_{X¬Y} = ∑_i (d_{Xi} / n_{Xi}) (1 - d_{Yi} / n_{Yi})`, divides
the expected number of derived alleles carried by a random chromosome from `X` but not by a random
chromosome from `Y` by the converse. With population frequencies `p_{Xi}`, `p_{Yi}`, the difference
of the two counts is `∑_i p_{Xi} - ∑_i p_{Yi}`; under neutral drift with equal mutation rates,
equal times since the split and no gene flow from outside, the expected numbers of derived alleles
per chromosome in `X` and in `Y` are equal whatever the population sizes, so the two expected
counts are equal and their ratio is `1` when they are nonzero.

## Main definitions

* `accumulationRatio`: the statistic `R_{X/Y}` of sample derived-allele counts.

## Main results

* `accumulationRatio_spec`: for samples with chromosomes from both populations at every site,
  `R_{X/Y}` is the ratio of the expected numbers of sites at which a random sampled chromosome
  from one population carries the derived allele and one from the other does not; for any
  frequencies, `∑ (p_X (1 - p_Y) - p_Y (1 - p_X)) = ∑ p_X - ∑ p_Y`; and under the neutral
  two-population Wright–Fisher model `law` at every site, with the same mutation probabilities in
  both populations, any population sizes with gene copies in every generation after the split,
  and migration only between the two populations, starting from a joint law of total mass `1`
  with equal expected frequencies at every site, the expected values of `∑ p_X` and `∑ p_Y` agree
  in every generation, and so do those of `∑ p_X (1 - p_Y)` and `∑ p_Y (1 - p_X)`, whose ratio is
  then `1` when they are nonzero.

## References

* R. Do, D. Balick, H. Li, I. Adzhubei, S. Sunyaev and D. Reich, No evidence that selection has
  been less effective at removing deleterious mutations in Europeans than in Africans, *Nature
  Genetics* 47 (2015) 126–131, main text and Online Methods,
  <https://doi.org/10.1038/ng.3186>.
-/

@[expose] public section

open Finset Domains.Biology.PopulationGenetics.TwoPopulationWrightFisher

namespace Domains.Biology.PopulationGenetics.DerivedAlleleAccumulation

variable {ι : Type*}

/-- **The $R_{X/Y}$ statistic.** For populations `X` and `Y` that descend from a common ancestral
population, with ancestral states fixed by an outgroup, and a finite set `s` of variable sites of
a class of sites (such as synonymous or non-synonymous sites) at which `dX i` of `nX i` sampled
chromosomes from `X`, and `dY i` of `nY i` from `Y`, carry the derived allele,
`accumulationRatio s dX nX dY nY = L_{X¬Y} / L_{Y¬X}`, where
`L_{X¬Y} = ∑_{i ∈ s} (dX i / nX i) (1 - dY i / nY i)` is, when every site has chromosomes
sampled from both populations, the expected number of derived alleles carried by a random sampled
chromosome from `X` but not by a random sampled chromosome from `Y`, and `L_{Y¬X}` is the
converse. Division follows Lean's convention `x / 0 = 0`: a site with no sampled chromosome
from a population counts as having derived-allele proportion `0` there, and the ratio is `0` when
`L_{Y¬X} = 0` (Do, Balick, Li, Adzhubei, Sunyaev and Reich, *Nature Genetics* 47 (2015) 126–131,
Online Methods). -/
noncomputable def accumulationRatio (s : Finset ι) (dX nX dY nY : ι → ℕ) : ℝ :=
  (∑ i ∈ s, (dX i / nX i : ℝ) * (1 - dY i / nY i)) /
    ∑ i ∈ s, (dY i / nY i : ℝ) * (1 - dX i / nX i)

/-- The proportion of pairs of a chromosome from each sample in which the first carries the
derived allele and the second does not. -/
private lemma card_filter_prod_div {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) (D : Finset (Fin n))
    (E : Finset (Fin m)) :
    (#{q : Fin n × Fin m | q.1 ∈ D ∧ q.2 ∉ E} : ℝ) / (n * m) =
      (#D / n : ℝ) * (1 - #E / m) := by
  have hcard : #{q : Fin n × Fin m | q.1 ∈ D ∧ q.2 ∉ E} = #D * (m - #E) := by
    rw [show ({q : Fin n × Fin m | q.1 ∈ D ∧ q.2 ∉ E} : Finset (Fin n × Fin m)) = D ×ˢ Eᶜ by
      ext q; simp, card_product, card_compl, Fintype.card_fin]
  have hE : #E ≤ m := by simpa using card_le_univ E
  rw [hcard, Nat.cast_mul, Nat.cast_sub hE]
  field_simp

/-- **Expected counts in the $R_{X/Y}$ statistic and their neutral expectation.**

1. For a finite set `s` of sites at which `nX i ≠ 0` chromosomes are sampled from `X` and
   `nY i ≠ 0` from `Y`, those of `X` carrying the derived allele forming `DX i` and those of `Y`
   forming `DY i`, `accumulationRatio s (#DX ·) nX (#DY ·) nY` is the ratio of
   `∑_{i ∈ s} #{(a, b) | a ∈ DX i, b ∉ DY i} / (nX i nY i)`, the expected number of sites at which
   a random chromosome from the sample of `X` carries the derived allele and a random chromosome
   from the sample of `Y` does not, to the converse.
2. For any frequencies `pX i`, `pY i` of the derived allele in `X` and `Y` at the sites `i ∈ s`,
   `∑ (pX i (1 - pY i) - pY i (1 - pX i)) = ∑ pX i - ∑ pY i`, the difference of the expected
   numbers of derived alleles per chromosome in `X` and in `Y`.
3. Let every site `i ∈ s` evolve neutrally under the two-population Wright–Fisher model `law`,
   with population sizes `MX t` and `MY t` (gene copies) in generation `t` after the split,
   `MX (t + 1) ≠ 0` and `MY (t + 1) ≠ 0`, fractions `mX t` of the parents of `X` drawn from `Y`
   and `mY t` of those of `Y` drawn from `X` (no parent from outside `X` and `Y`), and
   per-generation mutation probabilities `u i` (ancestral to derived) and `v i` (derived to
   ancestral) shared by `X` and `Y`, from a joint law `μ₀ i` of the counts at the split with total
   mass `1` and equal expected frequencies in `X` and `Y`; the frequencies in generation `T` are
   `pX i = a / MX T` and `pY i = b / MY T` for counts `(a, b)`, and the expected value of a sum
   over sites is the sum of the expected values at each site, whatever the linkage between sites.
   Then in every generation `T` the expected values of `∑ pX i` and `∑ pY i` are equal, whatever
   the population sizes; so are the expected values of `∑ pX i (1 - pY i)` and
   `∑ pY i (1 - pX i)`, and their ratio is `1` when they are nonzero.

(Do, Balick, Li, Adzhubei, Sunyaev and Reich, *Nature Genetics* 47 (2015) 126–131, main text
and Online Methods.) -/
theorem accumulationRatio_spec :
    (∀ (s : Finset ι) (nX nY : ι → ℕ) (DX : ∀ i, Finset (Fin (nX i)))
        (DY : ∀ i, Finset (Fin (nY i))), (∀ i ∈ s, nX i ≠ 0 ∧ nY i ≠ 0) →
      accumulationRatio s (fun i ↦ #(DX i)) nX (fun i ↦ #(DY i)) nY =
        (∑ i ∈ s, (#{q : Fin (nX i) × Fin (nY i) | q.1 ∈ DX i ∧ q.2 ∉ DY i} : ℝ) /
            (nX i * nY i)) /
          ∑ i ∈ s, (#{q : Fin (nY i) × Fin (nX i) | q.1 ∈ DY i ∧ q.2 ∉ DX i} : ℝ) /
            (nY i * nX i)) ∧
    (∀ (s : Finset ι) (pX pY : ι → ℝ),
      ∑ i ∈ s, (pX i * (1 - pY i) - pY i * (1 - pX i)) = ∑ i ∈ s, pX i - ∑ i ∈ s, pY i) ∧
    (∀ (s : Finset ι) (MX MY : ℕ → ℕ) (mX mY : ℕ → ℝ) (u v : ι → ℝ)
        (μ₀ : ι → Fin (MX 0 + 1) × Fin (MY 0 + 1) → ℝ),
      (∀ i ∈ s, ∑ q, μ₀ i q = 1) →
      (∀ i ∈ s, ∑ q, μ₀ i q * (q.1 / MX 0) = ∑ q, μ₀ i q * (q.2 / MY 0)) →
      (∀ t, MX (t + 1) ≠ 0) → (∀ t, MY (t + 1) ≠ 0) → ∀ T,
      ∑ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q * (q.1 / MX T) =
          ∑ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q * (q.2 / MY T) ∧
        ∑ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q *
            ((q.1 / MX T) * (1 - q.2 / MY T)) =
          ∑ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q *
            ((q.2 / MY T) * (1 - q.1 / MX T)) ∧
        (∑ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q *
            ((q.2 / MY T) * (1 - q.1 / MX T)) ≠ 0 →
          (∑ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q *
              ((q.1 / MX T) * (1 - q.2 / MY T))) /
            ∑ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q *
              ((q.2 / MY T) * (1 - q.1 / MX T)) = 1)) := by
  refine ⟨fun s nX nY DX DY hn ↦ ?_, fun s pX pY ↦ ?_, ?_⟩
  · rw [accumulationRatio]
    congr 1
    · exact sum_congr rfl fun i hi ↦ (card_filter_prod_div (hn i hi).1 (hn i hi).2 _ _).symm
    · exact sum_congr rfl fun i hi ↦ (card_filter_prod_div (hn i hi).2 (hn i hi).1 _ _).symm
  · rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  · intro s MX MY mX mY u v μ₀ hμ₀ hmean hMX hMY T
    have hE : ∀ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q * (q.1 / MX T) =
        ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q * (q.2 / MY T) :=
      fun i hi ↦ sum_law_mul_freq_eq (hμ₀ i hi) (hmean i hi) hMX hMY T
    have hL : ∑ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q *
          ((q.1 / MX T) * (1 - q.2 / MY T)) =
        ∑ i ∈ s, ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q *
          ((q.2 / MY T) * (1 - q.1 / MX T)) := by
      refine sum_congr rfl fun i hi ↦ ?_
      have h : ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q *
            ((q.1 / MX T) * (1 - q.2 / MY T)) =
          ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q * ((q.2 / MY T) * (1 - q.1 / MX T)) +
            (∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q * (q.1 / MX T) -
              ∑ q, law MX MY mX mY (u i) (v i) (μ₀ i) T q * (q.2 / MY T)) := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun q _ ↦ by ring
      rw [h, hE i hi, sub_self, add_zero]
    exact ⟨sum_congr rfl hE, hL, fun h ↦ by rw [hL, div_self h]⟩

end Domains.Biology.PopulationGenetics.DerivedAlleleAccumulation
