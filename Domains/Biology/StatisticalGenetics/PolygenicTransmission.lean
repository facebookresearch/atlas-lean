/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Mendelian transmission of a polygenic score

At each of `M` biallelic loci the alleles are `true`, the counted allele, and `false`. An
individual's genotype at locus `j` is an ordered pair `x j : Bool × Bool` of a maternal and a
paternal allele, as in the module `Domains.Biology.PopulationGenetics.HardyWeinberg`, and its
allele count `alleleCount (x j)` is the number of copies of `true`: `0`, `1` or `2`. For real
weights `β j`, the polygenic score of `x` is `polygenicScore β x = ∑_j β_j * alleleCount (x j)`,
and the mid-parent score of a mother with genotype `x` and a father with genotype `y` is
`midParentScore β x y = (polygenicScore β x + polygenicScore β y) / 2`.

A child receives at each locus `j` an allele `T^m_j` transmitted by its mother and an allele
`T^f_j` transmitted by its father, so its genotype is `j ↦ (T^m_j, T^f_j)` and its allele count at
`j` is `T^m_j + T^f_j`, counting `true` as `1` and `false` as `0`. Under Mendelian segregation,
given the parental genotypes, each parent transmits each of its two alleles at locus `j` with
probability `1/2`: the transmitted allele has law `transmit` of the parent's genotype at `j`. Then
`offspring_polygenicScore_mendelian_expectation` gives, for a probability measure `P` and measurable
genotypes and transmitted alleles:

* given each pair `(x, y)` of parental genotypes of nonzero probability, the child's score has
  conditional mean `midParentScore β x y`; this uses linearity of expectation only, and no
  independence between loci or between the parents;
* the child's deviation from the mid-parent score has mean `0`, whatever the law of the parental
  genotypes;
* given a pair `(x, y)` of nonzero probability under which the `2M` transmitted alleles are
  mutually independent (unlinked loci), the deviation has conditional variance
  `(1/4) * ∑_j β_j ^ 2 * (H^m_j + H^f_j)`, where `H^m_j` is `1` when `alleleCount (x j) = 1` (a
  heterozygous mother at `j`) and `0` otherwise, and `H^f_j` likewise for `y`: a homozygous parent
  transmits a fixed allele, and a heterozygous one transmits `true` with probability `1/2`, a
  `0`–`1` variable of variance `1/4`.

## Main definitions

* `alleleCount`: the number of copies of the allele `true` in a genotype at one locus.
* `polygenicScore`: the polygenic score `∑_j β_j * alleleCount (x j)` of a genotype `x`.
* `midParentScore`: the mean of the polygenic scores of the two parents.

## Main result

* `offspring_polygenicScore_mendelian_expectation`: the three items above.

## Implementation notes

Genotypes are ordered pairs of alleles, as in the Hardy–Weinberg model, so that a parent's two
alleles at a locus are told apart: `transmit (a, b)` gives each of the alleles `a` and `b`
probability `1/2`, and so the allele `a` probability `1` when `b = a`. The parental genotypes
take finitely many values, so conditioning on them is conditioning on each pair `(x, y)` of
genotypes with `P(g^m = x, g^f = y) ≠ 0`: the conditional measure is
`P[|{ω | g^m ω = x ∧ g^f ω = y}]`, the elementary conditional probability given that event. The
hypotheses and conclusions are stated pair by pair. The `2M` transmitted alleles are indexed by
`Fin M ⊕ Fin M`, the maternal ones on the left. At one locus, the variance
`p₁ * (1 - p₁) + p₂ * (1 - p₂)` (`pᵢ = gᵢ / 2`) of the allele count of the child of parents with
allele counts `g₁, g₂ ≤ 2` that transmit independently is also
`MathlibExt.Biology.PopulationGenetics.Classical.InfinitesimalLimit.variance_mendelLaw`, in the
module `Domains.Biology.PopulationGenetics.Classical.InfinitesimalLimit`, a model of the child's
counts rather than of the transmitted alleles.

## References

* D. J. Weiner, E. M. Wigdor, S. Ripke et al., *Polygenic transmission disequilibrium confirms
  that common and rare variation act additively to create risk for autism spectrum disorders*,
  Nat. Genet. 49 (2017), 978–985, https://doi.org/10.1038/ng.3863 (author manuscript
  PMC5552240): the expected value of a child's score is the mean of its parents' scores
  (introduction and Supplementary Figure 1), and in a randomly selected cohort of trios the
  children's average score is expected to equal the average mid-parent score (Supplementary
  Figure 1(a)); Online Methods, "Polygenic Risk Scoring" (the score) and "pTDT" (the mid-parent
  score).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit transmit_apply)

namespace Domains.Biology.StatisticalGenetics.PolygenicTransmission

/-- **Allele count of a genotype.** For a genotype `g = (g.1, g.2)` at a biallelic locus, an
ordered pair of a maternal and a paternal allele with `true` the counted allele, the number
`g.1.toNat + g.2.toNat` of copies of `true`, which is `0`, `1` or `2`. -/
def alleleCount (g : Bool × Bool) : ℕ := g.1.toNat + g.2.toNat

/-- **Polygenic score.** For real weights `β j` and a genotype `x j : Bool × Bool` at each of `M`
loci `j`, the weighted allele count `∑_j β_j * alleleCount (x j)`. Weiner et al. (2017, Online
Methods, "Polygenic Risk Scoring") compute the polygenic risk score of an individual as the
product of the effect size at each marker and the individual's count of reference alleles at it,
`0`, `1` or `2`, summed over the markers. -/
noncomputable def polygenicScore {M : ℕ} (β : Fin M → ℝ) (x : Fin M → Bool × Bool) : ℝ :=
  ∑ j, β j * alleleCount (x j)

/-- **Mid-parent score.** For real weights `β j` at `M` loci, a mother with genotype `x` and a
father with genotype `y`, the mean `(polygenicScore β x + polygenicScore β y) / 2` of their
polygenic scores: the mid-parent score `(PRS_mother + PRS_father) / 2` of Weiner et al. (2017,
Online Methods, "pTDT"). -/
noncomputable def midParentScore {M : ℕ} (β : Fin M → ℝ) (x y : Fin M → Bool × Bool) : ℝ :=
  (polygenicScore β x + polygenicScore β y) / 2

-- A parent with genotype `g` transmits the allele `true` with probability `alleleCount g / 2`.
theorem integral_toNat_transmit (g : Bool × Bool) :
    ∫ a, (a.toNat : ℝ) ∂(transmit g).toMeasure = alleleCount g / 2 := by
  rw [PMF.integral_eq_sum]
  obtain ⟨a, b⟩ := g
  simp only [Fintype.sum_bool, transmit_apply, smul_eq_mul]
  cases a <;> cases b <;> norm_num [alleleCount, ENNReal.inv_two_add_inv_two]

-- The transmitted allele, counted `0` or `1`, has variance `1/4` for a heterozygous parent and
-- `0` for a homozygous one.
theorem variance_toNat_transmit (g : Bool × Bool) :
    Var[fun a : Bool => (a.toNat : ℝ); (transmit g).toMeasure] =
      (if alleleCount g = 1 then 1 else 0) / 4 := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable, integral_toNat_transmit,
    PMF.integral_eq_sum]
  obtain ⟨a, b⟩ := g
  simp only [Fintype.sum_bool, transmit_apply, smul_eq_mul]
  cases a <;> cases b <;> norm_num [alleleCount, ENNReal.inv_two_add_inv_two]

variable {Ω : Type*} [MeasurableSpace Ω]

-- A real function of a measurable map to a finite type is integrable for every finite measure.
private theorem integrable_comp_of_finite {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {ν : Measure Ω} [IsFiniteMeasure ν] {Z : Ω → α}
    (hZ : Measurable Z) (F : α → ℝ) : Integrable (fun ω => F (Z ω)) ν :=
  (Integrable.of_finite (μ := ν.map Z)).comp_measurable hZ

-- If, under a measure `Q`, the alleles `T^m_j` and `T^f_j` transmitted at each locus have the laws
-- `transmit (x j)` and `transmit (y j)`, the child's score has mean the mid-parent score under `Q`.
theorem integral_offspringScore {Q : Measure Ω} {M : ℕ}
    (β : Fin M → ℝ) (x y : Fin M → Bool × Bool) {Tm Tf : Ω → Fin M → Bool}
    (hTm : ∀ j, HasLaw (fun ω => Tm ω j) (transmit (x j)).toMeasure Q)
    (hTf : ∀ j, HasLaw (fun ω => Tf ω j) (transmit (y j)).toMeasure Q) :
    ∫ ω, polygenicScore β (fun j => (Tm ω j, Tf ω j)) ∂Q = midParentScore β x y := by
  have hm : ∀ j, ∫ ω, ((Tm ω j).toNat : ℝ) ∂Q = alleleCount (x j) / 2 := fun j => by
    rw [← integral_toNat_transmit]
    exact (hTm j).integral_comp (f := fun a : Bool => (a.toNat : ℝ))
      (measurable_of_countable _).aestronglyMeasurable
  have hf : ∀ j, ∫ ω, ((Tf ω j).toNat : ℝ) ∂Q = alleleCount (y j) / 2 := fun j => by
    rw [← integral_toNat_transmit]
    exact (hTf j).integral_comp (f := fun a : Bool => (a.toNat : ℝ))
      (measurable_of_countable _).aestronglyMeasurable
  have im : ∀ j, Integrable (fun ω => ((Tm ω j).toNat : ℝ)) Q := fun j =>
    (hTm j).integrable_comp (f := fun a : Bool => (a.toNat : ℝ)) Integrable.of_finite
  have imf : ∀ j, Integrable (fun ω => ((Tf ω j).toNat : ℝ)) Q := fun j =>
    (hTf j).integrable_comp (f := fun a : Bool => (a.toNat : ℝ)) Integrable.of_finite
  simp only [polygenicScore, alleleCount, Nat.cast_add]
  rw [integral_finsetSum _ fun j _ => ?_]
  · simp only [integral_const_mul, integral_add (im _) (imf _), hm, hf, midParentScore,
      polygenicScore, alleleCount, Nat.cast_add]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · exact ((im j).add (imf j)).const_mul (β j)

-- If moreover the `2M` transmitted alleles are mutually independent under `Q`, the child's score
-- has variance `(1/4) * ∑_j β_j ^ 2 * (H^m_j + H^f_j)`.
theorem variance_offspringScore {Q : Measure Ω} {M : ℕ}
    (β : Fin M → ℝ) (x y : Fin M → Bool × Bool) {Tm Tf : Ω → Fin M → Bool}
    (hTm : ∀ j, HasLaw (fun ω => Tm ω j) (transmit (x j)).toMeasure Q)
    (hTf : ∀ j, HasLaw (fun ω => Tf ω j) (transmit (y j)).toMeasure Q)
    (hind : iIndepFun (fun (k : Fin M ⊕ Fin M) ω => Sum.elim (Tm ω) (Tf ω) k) Q) :
    Var[fun ω => polygenicScore β (fun j => (Tm ω j, Tf ω j)); Q] =
      1 / 4 * ∑ j, β j ^ 2 * ((if alleleCount (x j) = 1 then 1 else 0) +
        (if alleleCount (y j) = 1 then 1 else 0)) := by
  set w : Fin M ⊕ Fin M → ℝ := Sum.elim β β
  set X : Fin M ⊕ Fin M → Ω → ℝ :=
    fun k ω => w k * ((Sum.elim (Tm ω) (Tf ω) k).toNat : ℝ) with hX_def
  have hsum : (fun ω => polygenicScore β (fun j => (Tm ω j, Tf ω j))) = ∑ k, X k := by
    funext ω
    simp only [polygenicScore, alleleCount, Finset.sum_apply, X, w, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Nat.cast_add, mul_add, Finset.sum_add_distrib]
  have hlaw : ∀ k, HasLaw (fun ω => Sum.elim (Tm ω) (Tf ω) k)
      (transmit (Sum.elim x y k)).toMeasure Q := by
    rintro (j | j)
    · exact hTm j
    · exact hTf j
  have hX : ∀ k, MemLp (X k) 2 Q := fun k =>
    (hlaw k).memLp_comp (f := fun a : Bool => w k * (a.toNat : ℝ)) MemLp.of_discrete
  have hvar : ∀ k, Var[X k; Q] =
      w k ^ 2 * Var[fun a : Bool => (a.toNat : ℝ); (transmit (Sum.elim x y k)).toMeasure] := by
    intro k
    rw [hX_def]
    simp only
    rw [variance_const_mul, ← (hlaw k).map_eq,
      variance_map (measurable_of_countable _).aemeasurable (hlaw k).aemeasurable]
    rfl
  rw [hsum, IndepFun.variance_sum (fun k _ => hX k)]
  · rw [Fintype.sum_sum_type]
    simp only [hvar]
    dsimp only [w, Sum.elim_inl, Sum.elim_inr]
    simp only [variance_toNat_transmit]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · intro i _ j _ hij
    exact (hind.comp (fun k (a : Bool) => w k * (a.toNat : ℝ))
      (fun k => measurable_of_countable _)).indepFun hij

/-- **Mendelian expectation of an offspring polygenic score.** Let `P` be a probability measure
on `Ω` and `β j` real weights at `M` biallelic loci. Let `g^m, g^f : Ω → (Fin M → Bool × Bool)`
(`gm`, `gf`) be the genotypes of a mother and a father, and `T^m, T^f : Ω → (Fin M → Bool)` (`Tm`,
`Tf`) the alleles they transmit to their child at each locus, all measurable. The child's genotype
at locus `j` is `(T^m_j, T^f_j)`, with allele count `T^m_j + T^f_j` (counting `true` as `1` and
`false` as `0`), and its polygenic score is
`S^c = polygenicScore β (j ↦ (T^m_j, T^f_j)) = ∑_j β_j * (T^m_j + T^f_j)`. Assume Mendelian
segregation: for all genotypes `x, y` with `P(g^m = x, g^f = y) ≠ 0` and every locus `j`, under
`P` conditioned on `g^m = x, g^f = y`, the allele `T^m_j` has law `transmit (x j)` and `T^f_j` has
law `transmit (y j)`, so each parent transmits each of its two alleles at `j` with probability
`1/2`. Nothing is assumed of the law of `(g^m, g^f)` (it may come from a stratified, admixed or
assortatively mating population), of the dependence between loci, or of the dependence between the
two parents' transmissions. Then:

* for all `x, y` with `P(g^m = x, g^f = y) ≠ 0`, the conditional expectation of `S^c` given
  `g^m = x, g^f = y` is the mid-parent score `midParentScore β x y = (S(x) + S(y)) / 2`, where
  `S = polygenicScore β`;
* `E[S^c - S_MP] = 0`, where `S_MP = midParentScore β g^m g^f`;
* for all `x, y` with `P(g^m = x, g^f = y) ≠ 0` such that the `2M` transmitted alleles `T^m_j`
  and `T^f_j`, `j : Fin M`, are mutually independent under `P` conditioned on `g^m = x, g^f = y`
  (unlinked loci), the conditional variance of `S^c - S_MP` given `g^m = x, g^f = y` is
  `(1/4) * ∑_j β_j ^ 2 * (H^m_j + H^f_j)`, where `H^m_j` is `1` if `alleleCount (x j) = 1` (the
  mother is heterozygous at `j`) and `0` otherwise, and `H^f_j` is the same for `y`.

`P` is the law of the families studied: selecting the children on a trait correlated with their
transmitted alleles, such as affected children of unaffected parents, can change the conditional
laws of the transmissions, and the conclusions need not hold for the selected families. Weiner et
al. (2017) state the first item (introduction, as a consequence of a heterozygous parent's
transmitting each of its alleles with probability `1/2`, and Supplementary Figure 1), the second
for a randomly selected cohort of trios (Supplementary Figure 1(a)), and that selecting children
for a phenotypic deviation from their parents breaks these expectations (introduction and
Supplementary Figure 1(b)); the third item is derived here. -/
theorem offspring_polygenicScore_mendelian_expectation {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (β : Fin M → ℝ) {gm gf : Ω → Fin M → Bool × Bool} {Tm Tf : Ω → Fin M → Bool}
    (hgm : Measurable gm) (hgf : Measurable gf) (hTm : Measurable Tm) (hTf : Measurable Tf)
    (hmendm : ∀ x y, P {ω | gm ω = x ∧ gf ω = y} ≠ 0 → ∀ j,
      HasLaw (fun ω => Tm ω j) (transmit (x j)).toMeasure (P[|{ω | gm ω = x ∧ gf ω = y}]))
    (hmendf : ∀ x y, P {ω | gm ω = x ∧ gf ω = y} ≠ 0 → ∀ j,
      HasLaw (fun ω => Tf ω j) (transmit (y j)).toMeasure (P[|{ω | gm ω = x ∧ gf ω = y}])) :
    (∀ x y, P {ω | gm ω = x ∧ gf ω = y} ≠ 0 →
      ∫ ω, polygenicScore β (fun j => (Tm ω j, Tf ω j)) ∂(P[|{ω | gm ω = x ∧ gf ω = y}]) =
        midParentScore β x y) ∧
    ∫ ω, (polygenicScore β (fun j => (Tm ω j, Tf ω j)) - midParentScore β (gm ω) (gf ω)) ∂P =
      0 ∧
    (∀ x y, P {ω | gm ω = x ∧ gf ω = y} ≠ 0 →
      iIndepFun (fun (k : Fin M ⊕ Fin M) ω => Sum.elim (Tm ω) (Tf ω) k)
        (P[|{ω | gm ω = x ∧ gf ω = y}]) →
      Var[fun ω => polygenicScore β (fun j => (Tm ω j, Tf ω j)) -
          midParentScore β (gm ω) (gf ω); P[|{ω | gm ω = x ∧ gf ω = y}]] =
        1 / 4 * ∑ j, β j ^ 2 * ((if alleleCount (x j) = 1 then 1 else 0) +
          (if alleleCount (y j) = 1 then 1 else 0))) := by
  have hA : ∀ x y, MeasurableSet {ω | gm ω = x ∧ gf ω = y} := fun x y =>
    (hgm (measurableSet_singleton x)).inter (hgf (measurableSet_singleton y))
  -- Given `g^m = x, g^f = y`, the mid-parent score is almost surely `midParentScore β x y`.
  have hmp : ∀ x y, (fun ω => midParentScore β (gm ω) (gf ω)) =ᵐ[P[|{ω | gm ω = x ∧ gf ω = y}]]
      fun _ => midParentScore β x y := fun x y => by
    filter_upwards [ae_cond_mem (hA x y)] with ω hω
    rw [hω.1, hω.2]
  have hT : Measurable fun ω => (Tm ω, Tf ω) := hTm.prodMk hTf
  have hG : Measurable fun ω => (gm ω, gf ω) := hgm.prodMk hgf
  -- Both scores are functions of variables with finitely many values.
  have hSc : ∀ ν : Measure Ω, IsFiniteMeasure ν →
      Integrable (fun ω => polygenicScore β (fun j => (Tm ω j, Tf ω j))) ν := fun ν _ => by
    have h := integrable_comp_of_finite (ν := ν) hT
      (fun t : (Fin M → Bool) × (Fin M → Bool) => polygenicScore β (fun j => (t.1 j, t.2 j)))
    exact h
  have hMP : ∀ ν : Measure Ω, IsFiniteMeasure ν →
      Integrable (fun ω => midParentScore β (gm ω) (gf ω)) ν := fun ν _ => by
    have h := integrable_comp_of_finite (ν := ν) hG
      (fun g : (Fin M → Bool × Bool) × (Fin M → Bool × Bool) => midParentScore β g.1 g.2)
    exact h
  have hexp : ∀ x y, P {ω | gm ω = x ∧ gf ω = y} ≠ 0 →
      ∫ ω, polygenicScore β (fun j => (Tm ω j, Tf ω j)) ∂(P[|{ω | gm ω = x ∧ gf ω = y}]) =
        midParentScore β x y := fun x y hxy =>
    integral_offspringScore β x y (hmendm x y hxy) (hmendf x y hxy)
  refine ⟨hexp, ?_, fun x y hxy hind => ?_⟩
  · -- The law of total expectation over the finitely many pairs of parental genotypes.
    have hpre : ∀ g : (Fin M → Bool × Bool) × (Fin M → Bool × Bool),
        (fun ω => (gm ω, gf ω)) ⁻¹' {g} = {ω | gm ω = g.1 ∧ gf ω = g.2} := by
      intro g
      ext ω
      simp [Prod.ext_iff]
    rw [← sum_meas_smul_cond_fiber hG P, integral_finsetSum_measure fun g _ => ?_]
    · refine Finset.sum_eq_zero fun g _ => ?_
      rw [integral_smul_measure]
      rcases eq_or_ne (P ((fun ω => (gm ω, gf ω)) ⁻¹' {g})) 0 with h0 | h0
      · simp [h0]
      · rw [hpre] at h0 ⊢
        have := cond_isProbabilityMeasure (μ := P) h0
        rw [integral_sub (hSc _ inferInstance) (hMP _ inferInstance), hexp g.1 g.2 h0,
          integral_congr_ae (hmp g.1 g.2), integral_const]
        simp
    · exact ((hSc _ inferInstance).sub (hMP _ inferInstance)).smul_measure (measure_ne_top P _)
  · have := cond_isProbabilityMeasure (μ := P) hxy
    have hcongr : (fun ω => polygenicScore β (fun j => (Tm ω j, Tf ω j)) -
        midParentScore β (gm ω) (gf ω)) =ᵐ[P[|{ω | gm ω = x ∧ gf ω = y}]]
        fun ω => polygenicScore β (fun j => (Tm ω j, Tf ω j)) - midParentScore β x y := by
      filter_upwards [hmp x y] with ω hω
      rw [hω]
    rw [variance_congr hcongr,
      variance_sub_const (hSc _ inferInstance).aestronglyMeasurable]
    exact variance_offspringScore β x y (hmendm x y hxy) (hmendf x y hxy) hind

end Domains.Biology.StatisticalGenetics.PolygenicTransmission
