/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.PolygenicTransmission
public import MathlibExt.Probability.FiniteProbability
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import MathlibExt.Probability.ClassicalLimitTheorems
import MathlibExt.Probability.Statistics.Slutsky
import Mathlib.Probability.StrongLaw

/-!
# The polygenic transmission disequilibrium test

Let `n` families each consist of two genotyped parents and one child, with real polygenic scores
`c i` of the child, `m i` of the mother and `f i` of the father of family `i`, computed with the
same weights. The mid-parent score of family `i` is `(m i + f i) / 2`. Weiner et al. (2017)
define the **pTDT deviation** of family `i` as `(c i - (m i + f i) / 2) / s`, where `s` is the
standard deviation of the mid-parent scores of the sample, and the **pTDT statistic** as the
one-sample `t` statistic `D̄ / (s_D / √n)` of the deviations, where `D̄` is their mean and `s_D`
their standard deviation.

Both standard deviations here are sample standard deviations with divisor `n - 1`, the square
roots of `MathlibExt.Probability.FiniteProbability.sampleVarUnbiased`. When the mid-parent
scores are all equal (or `n ≤ 1`, where `sampleVarUnbiased` is `0`), every deviation is `0`, by
Lean's convention `x / 0 = 0`, and so is the statistic.

## Main definitions

* `ptdtDeviation`: the pTDT deviation of each family.
* `ptdtStatistic`: the pTDT statistic.

## Main results

* `ptdtStatistic_eq_of_sampleVarUnbiased_ne_zero`: when the mid-parent scores are not all
  equal, the common scale factor cancels, and the statistic is `√n x̄ / s_x` for the
  differences `x i = c i - (m i + f i) / 2`.
* `ptdtStatistic_of_sampleVarUnbiased_eq_zero`: otherwise the statistic is `0`.
* `integral_ptdtDeviation_eq_zero`: under Mendelian segregation given the parents' genotypes,
  each deviation has conditional mean `0` given the parents' genotypes, and so the mean
  deviation `D̄` has mean `0`.
* `tendstoInDistribution_ptdtStatistic`: for independent, identically distributed families
  whose child-minus-mid-parent difference has mean `0`, finite positive variance, and whose
  mid-parent score has finite positive variance, the statistic converges in distribution to a
  standard normal law as the number of families tends to infinity.
* `tendstoInDistribution_ptdtStatistic_of_mendelian`: the same for polygenic scores of
  genotypes under Mendelian segregation, where the mean `0` comes from
  `offspring_polygenicScore_mendelian_expectation`, in the module
  `Domains.Biology.StatisticalGenetics.PolygenicTransmission`.

## References

* D. J. Weiner, E. M. Wigdor, S. Ripke et al., *Polygenic transmission disequilibrium confirms
  that common and rare variation act additively to create risk for autism spectrum disorders*,
  Nat. Genet. 49 (2017), 978–985, https://doi.org/10.1038/ng.3863 (author manuscript
  PMC5552240): Online Methods, "pTDT" (the pTDT deviation and the statistic, evaluated as a
  two-sided one-sample `t` test), and the introduction (the expected value of a child's score
  is the mid-parent score).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open MathlibExt.Probability.FiniteProbability (sampleMean sampleVarUnbiased sampleMean_eq_sum_div
  sampleVarUnbiased_eq_sum_div sum_sq_sub_sampleMean)
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg (transmit)
open Domains.Biology.StatisticalGenetics.PolygenicTransmission (polygenicScore midParentScore
  integral_offspringScore offspring_polygenicScore_mendelian_expectation)

namespace Domains.Biology.StatisticalGenetics.PolygenicTransmissionDisequilibrium

/-- **pTDT deviation.** For `n` families, with real polygenic scores `c i` of the child, `m i`
of the mother and `f i` of the father of family `i`, the pTDT deviation of family `i` is
`D_i = (c i - (m i + f i) / 2) / s`: the child's score minus the mid-parent score
`(m i + f i) / 2`, divided by the sample standard deviation `s` of the mid-parent scores
`(m j + f j) / 2` of the `n` families, the square root of `∑_j (MP_j - MP̄) ^ 2 / (n - 1)` with
`MP̄` their mean. If the mid-parent scores are all equal, or `n ≤ 1`, then `s = 0` and every
`D_i` is `0`, by the convention `x / 0 = 0`.

Source: D. J. Weiner, E. M. Wigdor, S. Ripke et al., "Polygenic transmission disequilibrium
confirms that common and rare variation act additively to create risk for autism spectrum
disorders", Nat. Genet. 49 (2017), Online Methods, "pTDT", which divides by "the standard
deviation of the sample-specific mid-parent PRS"; the divisor `n - 1` and the value at `s = 0`
are chosen here. -/
noncomputable def ptdtDeviation {n : ℕ} (c m f : Fin n → ℝ) (i : Fin n) : ℝ :=
  (c i - (m i + f i) / 2) / √(sampleVarUnbiased fun j => (m j + f j) / 2)

/-- **pTDT statistic.** For `n` families, with real polygenic scores `c i` of the child, `m i` of
the mother and `f i` of the father of family `i`, and pTDT deviations
`D_i = (c i - (m i + f i) / 2) / s` (`s` the sample standard deviation of the mid-parent scores
`(m j + f j) / 2`), the pTDT statistic is the one-sample `t` statistic
`t = D̄ / (s_D / √n)`, where `D̄ = (∑_i D_i) / n` is the mean of the deviations and `s_D` their
sample standard deviation, the square root of `∑_i (D_i - D̄) ^ 2 / (n - 1)`. Where `s_D = 0`,
or `n = 0`, the statistic is `0`, by the convention `x / 0 = 0`.

Source: D. J. Weiner, E. M. Wigdor, S. Ripke et al., "Polygenic transmission disequilibrium
confirms that common and rare variation act additively to create risk for autism spectrum
disorders", Nat. Genet. 49 (2017), Online Methods, "pTDT", which defines
`t_pTDT = mean(pTDT deviation) / (SD(pTDT deviation) / √n)`, with `n` the number of families,
and evaluates it as a two-sided one-sample `t` test; the divisor `n - 1` and the value at
`s_D = 0` are chosen here. -/
noncomputable def ptdtStatistic {n : ℕ} (c m f : Fin n → ℝ) : ℝ :=
  sampleMean (ptdtDeviation c m f) / (√(sampleVarUnbiased (ptdtDeviation c m f)) / √n)

/-! ### The scale factor cancels -/

private theorem sampleMean_div_const {ι : Type*} [Fintype ι] (x : ι → ℝ) (s : ℝ) :
    sampleMean (fun i => x i / s) = sampleMean x / s := by
  rw [sampleMean_eq_sum_div, sampleMean_eq_sum_div, ← Finset.sum_div, div_right_comm]

private theorem sampleVarUnbiased_div_const {ι : Type*} [Fintype ι] (x : ι → ℝ) (s : ℝ) :
    sampleVarUnbiased (fun i => x i / s) = sampleVarUnbiased x / s ^ 2 := by
  rw [sampleVarUnbiased_eq_sum_div, sampleVarUnbiased_eq_sum_div, sampleMean_div_const]
  simp only [← sub_div, div_pow]
  rw [← Finset.sum_div, div_right_comm]

private theorem sampleVarUnbiased_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ sampleVarUnbiased x := by
  rw [sampleVarUnbiased_eq_sum_div]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · refine div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
    have : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    linarith

/-- **The scale factor of the pTDT statistic cancels.** For `n` families with real polygenic
scores `c i` of the child, `m i` of the mother and `f i` of the father of family `i`, let `t` be
their pTDT statistic. The pTDT deviation of family `i` is `D_i = (c i - (m i + f i) / 2) / s`,
with `s` the sample standard deviation (divisor `n - 1`) of the mid-parent scores
`(m j + f j) / 2`, and the pTDT statistic is `t = D̄ / (s_D / √n)`, with `D̄` the mean and `s_D`
the sample standard deviation (divisor `n - 1`) of the `D_i`; a division by `0` gives `0`.

Write `x i = c i - (m i + f i) / 2` for the child-minus-mid-parent differences. If the sample
variance `∑_j (MP_j - MP̄) ^ 2 / (n - 1)` of the mid-parent scores `MP_j = (m j + f j) / 2` is not
`0`, then `t = √n x̄ / s_x`, where `x̄ = (∑_i x i) / n` is the mean of the differences and
`s_x` their sample standard deviation, the square root of `∑_i (x i - x̄) ^ 2 / (n - 1)`; where
`s_x = 0`, both `t` and `√n x̄ / s_x` are `0`, by the convention `x / 0 = 0`.

Source: derived here, for the pTDT statistic of D. J. Weiner, E. M. Wigdor, S. Ripke et al.,
"Polygenic transmission disequilibrium confirms that common and rare variation act additively to
create risk for autism spectrum disorders", Nat. Genet. 49 (2017), Online Methods, "pTDT". -/
theorem ptdtStatistic_eq_of_sampleVarUnbiased_ne_zero {n : ℕ} (c m f : Fin n → ℝ)
    (h : sampleVarUnbiased (fun j => (m j + f j) / 2) ≠ 0) :
    ptdtStatistic c m f =
      √n * sampleMean (fun i => c i - (m i + f i) / 2) /
        √(sampleVarUnbiased fun i => c i - (m i + f i) / 2) := by
  set s := √(sampleVarUnbiased fun j => (m j + f j) / 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (lt_of_le_of_ne (sampleVarUnbiased_nonneg _) (Ne.symm h))
  have hD : ptdtDeviation c m f = fun i => (c i - (m i + f i) / 2) / s := rfl
  rw [ptdtStatistic, hD, sampleMean_div_const, sampleVarUnbiased_div_const,
    Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le]
  set a := sampleMean fun i => c i - (m i + f i) / 2
  set b := √(sampleVarUnbiased fun i => c i - (m i + f i) / 2)
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div_div_cancel_right₀ hs.ne', mul_comm]

/-- **The pTDT statistic when the mid-parent scores are all equal.** For `n` families with real
polygenic scores `c i` of the child, `m i` of the mother and `f i` of the father of family `i`,
let `t` be their pTDT statistic. The pTDT deviation of family `i` is
`D_i = (c i - (m i + f i) / 2) / s`, with `s` the sample standard deviation (divisor `n - 1`) of
the mid-parent scores `(m j + f j) / 2`, and the pTDT statistic is `t = D̄ / (s_D / √n)`, with
`D̄` the mean and `s_D` the sample standard deviation (divisor `n - 1`) of the `D_i`; a division
by `0` gives `0`.

If the sample variance `∑_j (MP_j - MP̄) ^ 2 / (n - 1)` of the mid-parent scores
`MP_j = (m j + f j) / 2` is `0` (the mid-parent scores are all equal, or `n ≤ 1`), then every
`D_i` is `0`, by the convention `x / 0 = 0`, and so `t = 0`.

Source: derived here, for the pTDT statistic of D. J. Weiner, E. M. Wigdor, S. Ripke et al.,
"Polygenic transmission disequilibrium confirms that common and rare variation act additively to
create risk for autism spectrum disorders", Nat. Genet. 49 (2017), Online Methods, "pTDT". -/
theorem ptdtStatistic_of_sampleVarUnbiased_eq_zero {n : ℕ} (c m f : Fin n → ℝ)
    (h : sampleVarUnbiased (fun j => (m j + f j) / 2) = 0) :
    ptdtStatistic c m f = 0 := by
  have hD : ptdtDeviation c m f = fun _ => 0 := by
    funext i
    simp [ptdtDeviation, h]
  simp [ptdtStatistic, hD, sampleMean_eq_sum_div]

/-! ### Mean zero under Mendelian segregation -/

section MeanZero

variable {Ω : Type*} [MeasurableSpace Ω]

-- A real function of a measurable map to a finite type is integrable for every finite measure.
private theorem integrable_comp_of_finite {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] {ν : Measure Ω} [IsFiniteMeasure ν] {Z : Ω → α}
    (hZ : Measurable Z) (F : α → ℝ) : Integrable (fun ω => F (Z ω)) ν :=
  (Integrable.of_finite (μ := ν.map Z)).comp_measurable hZ

/-- **The pTDT deviation has mean zero under Mendelian segregation.** Let `P` be a probability
measure on `Ω` and `β j` real weights at `M` biallelic loci. For each of `n` families `i`, let
`g^m_i, g^f_i : Ω → (Fin M → Bool × Bool)` (`gm i`, `gf i`) be the genotypes of the mother and
the father, and `T^m_i, T^f_i : Ω → (Fin M → Bool)` (`Tm i`, `Tf i`) the alleles they transmit to
the child at each locus, all measurable. A genotype at one locus is an ordered pair of alleles,
with `true` the counted allele. The child's polygenic score is
`S^c_i = ∑_j β_j (T^m_{i,j} + T^f_{i,j})`, counting `true` as `1` and `false` as `0`, and the
parents' scores are `S^m_i = ∑_j β_j a(g^m_{i,j})` and `S^f_i = ∑_j β_j a(g^f_{i,j})`, where
`a(g)` is the number of copies of `true` in a genotype `g` at one locus. Let
`D_i = (S^c_i - (S^m_i + S^f_i) / 2) / s` be the pTDT deviation of family `i`, with `s` the
sample standard deviation (divisor `n - 1`) of the `n` mid-parent scores `(S^m_k + S^f_k) / 2`,
and `D_i = 0` when `s = 0`. Assume Mendelian segregation given the parents' genotypes: for every
assignment `g` of a pair `g i = (x_i, y_i)` of genotypes to each family with
`P(g^m_i = x_i, g^f_i = y_i for all i) ≠ 0`, every family `i` and every locus `j`, under `P`
conditioned on that event, the mother of family `i` transmits each of the two alleles of `x_i j`
with probability `1/2` (`T^m_{i,j}` has law `transmit (x_i j)`), and the father each of those of
`y_i j` (`T^f_{i,j}` has law `transmit (y_i j)`). Nothing is assumed of the law of the parents'
genotypes, of the dependence between loci or between families. Then:

* for every such `g` and every family `i`, the conditional expectation of `D_i` given that the
  parents' genotypes are `g` is `0`;
* the mean deviation `D̄ = (∑_i D_i) / n` has expectation `0`.

Source: D. J. Weiner, E. M. Wigdor, S. Ripke et al., "Polygenic transmission disequilibrium
confirms that common and rare variation act additively to create risk for autism spectrum
disorders", Nat. Genet. 49 (2017), introduction, which states that the expected value of a
child's score is the mean of its parents' scores; the two items above are derived here, from
`Domains.Biology.StatisticalGenetics.PolygenicTransmission.integral_offspringScore`. -/
theorem integral_ptdtDeviation_eq_zero {P : Measure Ω} [IsProbabilityMeasure P] {M n : ℕ}
    (β : Fin M → ℝ) {gm gf : Fin n → Ω → Fin M → Bool × Bool} {Tm Tf : Fin n → Ω → Fin M → Bool}
    (hgm : ∀ i, Measurable (gm i)) (hgf : ∀ i, Measurable (gf i))
    (hTm : ∀ i, Measurable (Tm i)) (hTf : ∀ i, Measurable (Tf i))
    (hmendm : ∀ g : Fin n → (Fin M → Bool × Bool) × (Fin M → Bool × Bool),
      P {ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2} ≠ 0 → ∀ i j,
        HasLaw (fun ω => Tm i ω j) (transmit ((g i).1 j)).toMeasure
          (P[|{ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2}]))
    (hmendf : ∀ g : Fin n → (Fin M → Bool × Bool) × (Fin M → Bool × Bool),
      P {ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2} ≠ 0 → ∀ i j,
        HasLaw (fun ω => Tf i ω j) (transmit ((g i).2 j)).toMeasure
          (P[|{ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2}])) :
    let D : Ω → Fin n → ℝ := fun ω => ptdtDeviation
      (fun i => polygenicScore β (fun j => (Tm i ω j, Tf i ω j)))
      (fun i => polygenicScore β (gm i ω)) (fun i => polygenicScore β (gf i ω))
    (∀ g : Fin n → (Fin M → Bool × Bool) × (Fin M → Bool × Bool),
      P {ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2} ≠ 0 → ∀ i,
        ∫ ω, D ω i ∂(P[|{ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2}]) = 0) ∧
      ∫ ω, sampleMean (D ω) ∂P = 0 := by
  intro D
  set G : Ω → Fin n → (Fin M → Bool × Bool) × (Fin M → Bool × Bool) :=
    fun ω i => (gm i ω, gf i ω) with hG_def
  have hG : Measurable G := Measurable.of_eval fun i => (hgm i).prodMk (hgf i)
  have hpre : ∀ g, G ⁻¹' {g} = {ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2} := by
    intro g
    ext ω
    simp [G, funext_iff, Prod.ext_iff]
  set T : Ω → Fin n → (Fin M → Bool) × (Fin M → Bool) := fun ω i => (Tm i ω, Tf i ω)
  have hT : Measurable T := Measurable.of_eval fun i => (hTm i).prodMk (hTf i)
  -- Every deviation is a function of the parents' genotypes and the transmitted alleles.
  have hDint : ∀ (ν : Measure Ω) [IsFiniteMeasure ν] (i : Fin n), Integrable (fun ω => D ω i) ν :=
    fun ν _ i => by
      have h := integrable_comp_of_finite (ν := ν) (hG.prodMk hT)
        (fun p : (Fin n → (Fin M → Bool × Bool) × (Fin M → Bool × Bool)) ×
            (Fin n → (Fin M → Bool) × (Fin M → Bool)) =>
          ptdtDeviation (fun i => polygenicScore β (fun j => ((p.2 i).1 j, (p.2 i).2 j)))
            (fun i => polygenicScore β (p.1 i).1) (fun i => polygenicScore β (p.1 i).2) i)
      exact h
  have hcond : ∀ g : Fin n → (Fin M → Bool × Bool) × (Fin M → Bool × Bool),
      P {ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2} ≠ 0 → ∀ i,
        ∫ ω, D ω i ∂(P[|{ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2}]) = 0 := by
    intro g hg i
    set A := {ω | ∀ i, gm i ω = (g i).1 ∧ gf i ω = (g i).2}
    have hA : MeasurableSet A := by
      have h := hG (measurableSet_singleton g)
      rwa [hpre g] at h
    -- Given the parents' genotypes `g`, the scaling `s` is almost surely a constant `s₀`.
    set s₀ := √(sampleVarUnbiased fun j =>
      (polygenicScore β (g j).1 + polygenicScore β (g j).2) / 2)
    have hae : (fun ω => D ω i) =ᵐ[P[|A]] fun ω =>
        (polygenicScore β (fun j => (Tm i ω j, Tf i ω j)) - midParentScore β (g i).1 (g i).2) /
          s₀ := by
      filter_upwards [ae_cond_mem hA] with ω hω
      have hmo : ∀ k, gm k ω = (g k).1 := fun k => (hω k).1
      have hfa : ∀ k, gf k ω = (g k).2 := fun k => (hω k).2
      simp only [D, ptdtDeviation, hmo, hfa, midParentScore, s₀]
    have := cond_isProbabilityMeasure (μ := P) hg
    have hSc := integrable_comp_of_finite (ν := P[|A]) hT
      (fun t : Fin n → (Fin M → Bool) × (Fin M → Bool) =>
        polygenicScore β (fun j => ((t i).1 j, (t i).2 j)))
    rw [integral_congr_ae hae, integral_div, integral_sub hSc (integrable_const _),
      integral_offspringScore β (g i).1 (g i).2 (hmendm g hg i) (hmendf g hg i),
      integral_const]
    simp
  refine ⟨hcond, ?_⟩
  -- The law of total expectation over the finitely many genotypes of the parents.
  rw [← sum_meas_smul_cond_fiber hG P, integral_finsetSum_measure fun g _ => ?_]
  · refine Finset.sum_eq_zero fun g _ => ?_
    rw [integral_smul_measure]
    rcases eq_or_ne (P (G ⁻¹' {g})) 0 with h0 | h0
    · simp [h0]
    · rw [hpre] at h0 ⊢
      have := cond_isProbabilityMeasure (μ := P) h0
      simp only [sampleMean_eq_sum_div]
      rw [integral_div, integral_finsetSum _ fun i _ => hDint _ i]
      simp [hcond g h0]
  · simp only [sampleMean_eq_sum_div]
    exact ((integrable_finsetSum _ fun i _ => hDint _ i).div_const _).smul_measure
      (measure_ne_top P _)

end MeanZero

/-! ### Asymptotic normality -/

section Asymptotics

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']

-- The sample variance of `n` real numbers, through the sums of the numbers and their squares.
private theorem sampleVarUnbiased_fin_eq (x : ℕ → ℝ) (n : ℕ) :
    sampleVarUnbiased (fun i : Fin n => x i) =
      ((∑ i ∈ range n, x i ^ 2) / n - ((∑ i ∈ range n, x i) / n) ^ 2) * (n / (n - 1)) := by
  rw [sampleVarUnbiased_eq_sum_div, sum_sq_sub_sampleMean, sampleMean_eq_sum_div,
    Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i => x i ^ 2) n,
    Fin.sum_univ_eq_sum_range x n]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp

-- The strong law of large numbers for the sample variance of i.i.d. square-integrable variables.
private theorem ae_tendsto_sampleVarUnbiased {X : ℕ → Ω → ℝ} (h2 : MemLp (X 0) 2 P)
    (hind : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => sampleVarUnbiased (fun i : Fin n => X i ω)) atTop
      (𝓝 Var[X 0; P]) := by
  have hsq : Measurable fun x : ℝ => x ^ 2 := measurable_id.pow_const 2
  have h1 := strong_law_ae_real X (h2.integrable one_le_two)
    (fun i j hij => hind.indepFun hij) hident
  have h2' := strong_law_ae_real (fun k ω => X k ω ^ 2) h2.integrable_sq
    (fun i j hij => (hind.comp (fun _ x => x ^ 2) fun _ => hsq).indepFun hij)
    (fun k => (hident k).comp hsq)
  have hfrac : Tendsto (fun n : ℕ => (n : ℝ) / (n - 1)) atTop (𝓝 1) := by
    simpa [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)
  filter_upwards [h1, h2'] with ω hm hq
  simp_rw [sampleVarUnbiased_fin_eq (fun k => X k ω)]
  rw [variance_eq_sub h2, ← mul_one (_ - _)]
  exact (hq.sub (hm.pow 2)).mul hfrac

-- The sample variance as a measurable function of the data.
private theorem measurable_sampleVarUnbiased (n : ℕ) :
    Measurable fun x : Fin n → ℝ => sampleVarUnbiased x := by
  simp only [sampleVarUnbiased_eq_sum_div, sampleMean_eq_sum_div]
  fun_prop

-- The pTDT statistic of the first `n` families: the standardized sum of the differences times a
-- correction factor, which is `0` where the mid-parent scores are all equal.
private theorem ptdtStatistic_eq_sum_mul (c m f : ℕ → ℝ) (n : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    ptdtStatistic (fun i : Fin n => c i) (fun i => m i) (fun i => f i) =
      (∑ k ∈ range n, (c k - (m k + f k) / 2)) / (σ * √n) *
        (if sampleVarUnbiased (fun i : Fin n => (m i + f i) / 2) = 0 then 0
          else σ / √(sampleVarUnbiased fun i : Fin n => c i - (m i + f i) / 2)) := by
  split_ifs with hy
  · rw [ptdtStatistic_of_sampleVarUnbiased_eq_zero _ _ _ hy, mul_zero]
  · rw [ptdtStatistic_eq_of_sampleVarUnbiased_ne_zero _ _ _ hy, sampleMean_eq_sum_div,
      Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => c k - (m k + f k) / 2) n]
    set q := √(sampleVarUnbiased fun i : Fin n => c i - (m i + f i) / 2)
    set S := ∑ k ∈ range n, (c k - (m k + f k) / 2)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [S]
    have hn' : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)).ne'
    have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    rcases eq_or_ne q 0 with hq | hq
    · simp [hq]
    · have h1 : √(n : ℝ) * (S / n) = S / √n := by
        calc √(n : ℝ) * (S / n) = √(n : ℝ) * (S / (√(n : ℝ) * √(n : ℝ))) := by rw [hnn]
          _ = S / √n := by field_simp
      rw [h1]
      field_simp

/-- **Asymptotic normality of the pTDT statistic.** Let `P` be a probability measure on `Ω`, and
for each family `k : ℕ` let `C k`, `Mo k` and `Fa k` be the real polygenic scores of the child,
the mother and the father. Assume that the families' score triples `(C k, Mo k, Fa k)` are
independent and identically distributed, that the child-minus-mid-parent difference
`X = C 0 - (Mo 0 + Fa 0) / 2` has mean `0` and finite, positive variance, and that the mid-parent
score `(Mo 0 + Fa 0) / 2` has finite, positive variance. Let `t_n = D̄_n / (s_{D,n} / √n)` be the
pTDT statistic of the first `n` families, where `D_k = (C k - (Mo k + Fa k) / 2) / s_n` for
`k < n`, `s_n` is the sample standard deviation (divisor `n - 1`) of the mid-parent scores
`(Mo k + Fa k) / 2`, `k < n`, `D̄_n` and `s_{D,n}` are the mean and the sample standard deviation
(divisor `n - 1`) of `D_0, …, D_{n-1}`, and a division by `0` gives `0`. Then `t_n` converges in
distribution, as `n → ∞`, to a random variable `Z` (on any probability space) with the standard
normal law `N(0, 1)`.

Source: derived here, from the central limit theorem, the strong law of large numbers and
Slutsky's theorem, for the pTDT statistic of D. J. Weiner, E. M. Wigdor, S. Ripke et al.,
"Polygenic transmission disequilibrium confirms that common and rare variation act additively to
create risk for autism spectrum disorders", Nat. Genet. 49 (2017), Online Methods, "pTDT"; the
source evaluates the statistic as a one-sample `t` test and does not prove a limit law. -/
theorem tendstoInDistribution_ptdtStatistic {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    {C Mo Fa : ℕ → Ω → ℝ} (hind : iIndepFun (fun k ω => (C k ω, Mo k ω, Fa k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω => (C k ω, Mo k ω, Fa k ω))
      (fun ω => (C 0 ω, Mo 0 ω, Fa 0 ω)) P P)
    (hmean : ∫ ω, (C 0 ω - (Mo 0 ω + Fa 0 ω) / 2) ∂P = 0)
    (hvarX : 0 < Var[fun ω => C 0 ω - (Mo 0 ω + Fa 0 ω) / 2; P])
    (hvarY : 0 < Var[fun ω => (Mo 0 ω + Fa 0 ω) / 2; P]) :
    TendstoInDistribution
      (fun n ω => ptdtStatistic (fun i : Fin n => C i ω) (fun i => Mo i ω) (fun i => Fa i ω))
      atTop Z (fun _ => P) P' := by
  have gX : Measurable fun p : ℝ × ℝ × ℝ => p.1 - (p.2.1 + p.2.2) / 2 := by fun_prop
  have gY : Measurable fun p : ℝ × ℝ × ℝ => (p.2.1 + p.2.2) / 2 := by fun_prop
  have hXind : iIndepFun (fun k ω => C k ω - (Mo k ω + Fa k ω) / 2) P :=
    hind.comp (fun _ p => p.1 - (p.2.1 + p.2.2) / 2) fun _ => gX
  have hYind : iIndepFun (fun k ω => (Mo k ω + Fa k ω) / 2) P :=
    hind.comp (fun _ p => (p.2.1 + p.2.2) / 2) fun _ => gY
  have hXident : ∀ k, IdentDistrib (fun ω => C k ω - (Mo k ω + Fa k ω) / 2)
      (fun ω => C 0 ω - (Mo 0 ω + Fa 0 ω) / 2) P P := fun k => (hident k).comp gX
  have hYident : ∀ k, IdentDistrib (fun ω => (Mo k ω + Fa k ω) / 2)
      (fun ω => (Mo 0 ω + Fa 0 ω) / 2) P P := fun k => (hident k).comp gY
  -- A positive variance is finite: Mathlib's variance of a variable that is not square-integrable
  -- is `0`.
  have hX2 : MemLp (fun ω => C 0 ω - (Mo 0 ω + Fa 0 ω) / 2) 2 P := by
    by_contra h
    rw [variance_of_not_memLp (hXident 0).aemeasurable_fst.aestronglyMeasurable h] at hvarX
    exact lt_irrefl _ hvarX
  have hY2 : MemLp (fun ω => (Mo 0 ω + Fa 0 ω) / 2) 2 P := by
    by_contra h
    rw [variance_of_not_memLp (hYident 0).aemeasurable_fst.aestronglyMeasurable h] at hvarY
    exact lt_irrefl _ hvarY
  obtain ⟨σ, hσeq⟩ : ∃ σ, √(Var[fun ω => C 0 ω - (Mo 0 ω + Fa 0 ω) / 2; P]) = σ := ⟨_, rfl⟩
  have hσ : 0 < σ := hσeq ▸ Real.sqrt_pos.2 hvarX
  -- The central limit theorem for the differences, whose mean is `0`.
  have hA : TendstoInDistribution
      (fun n ω => (∑ k ∈ range n, (C k ω - (Mo k ω + Fa k ω) / 2)) / (σ * √n)) atTop Z
      (fun _ => P) P' := by
    have h := CDIS.clt_standardized (X := fun k ω => C k ω - (Mo k ω + Fa k ω) / 2) hZ hX2
      hXind hXident hvarX
    refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
    simp only [hmean, mul_zero, sub_zero, hσeq]
  -- The correction factor `σ / s_x`, set to `0` where the mid-parent scores are all equal,
  -- tends to `1` almost surely, by the strong law of large numbers.
  have hSX := ae_tendsto_sampleVarUnbiased hX2 hXind hXident
  have hSY := ae_tendsto_sampleVarUnbiased hY2 hYind hYident
  have hBlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ =>
      if sampleVarUnbiased (fun i : Fin n => (Mo i ω + Fa i ω) / 2) = 0 then (0 : ℝ)
      else σ / √(sampleVarUnbiased fun i : Fin n => C i ω - (Mo i ω + Fa i ω) / 2))
      atTop (𝓝 1) := by
    filter_upwards [hSX, hSY] with ω hx hy
    have hlim : Tendsto (fun n : ℕ =>
        σ / √(sampleVarUnbiased fun i : Fin n => C i ω - (Mo i ω + Fa i ω) / 2)) atTop (𝓝 1) := by
      have h := tendsto_const_nhds (x := σ) |>.div hx.sqrt (hσeq ▸ hσ.ne')
      rwa [hσeq, div_self hσ.ne'] at h
    refine hlim.congr' ?_
    filter_upwards [hy.eventually_ne hvarY.ne'] with n hn
    simp only [hn, ite_false]
  have hBm : ∀ n, AEMeasurable (fun ω =>
      if sampleVarUnbiased (fun i : Fin n => (Mo i ω + Fa i ω) / 2) = 0 then (0 : ℝ)
      else σ / √(sampleVarUnbiased fun i : Fin n => C i ω - (Mo i ω + Fa i ω) / 2)) P := by
    intro n
    have hx : AEMeasurable (fun ω (i : Fin n) => C i ω - (Mo i ω + Fa i ω) / 2) P :=
      AEMeasurable.of_eval fun i => (hXident i).aemeasurable_fst
    have hy : AEMeasurable (fun ω (i : Fin n) => (Mo i ω + Fa i ω) / 2) P :=
      AEMeasurable.of_eval fun i => (hYident i).aemeasurable_fst
    have hs := measurable_sampleVarUnbiased n
    have hΨ : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        if sampleVarUnbiased p.2 = 0 then (0 : ℝ) else σ / √(sampleVarUnbiased p.1) :=
      Measurable.ite (measurableSet_eq_fun (hs.comp measurable_snd) measurable_const)
        measurable_const (measurable_const.div (hs.comp measurable_fst).sqrt)
    have h := hΨ.comp_aemeasurable (hx.prodMk hy)
    exact h
  have hBprob := tendstoInMeasure_of_tendsto_ae (fun n => (hBm n).aestronglyMeasurable) hBlim
  -- Slutsky's theorem.
  have hAB := hA.mul_of_tendstoInMeasure_const hBprob hBm
  refine hAB.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => one_mul (Z ω))
  beta_reduce
  rw [ptdtStatistic_eq_sum_mul (fun k => C k ω) (fun k => Mo k ω) (fun k => Fa k ω) n hσ.ne']

/-- **Asymptotic normality of the pTDT statistic under Mendelian segregation.** Let `P` be a
probability measure on `Ω` and `β j` real weights at `M` biallelic loci. For each family
`k : ℕ` let `g^m_k, g^f_k : Ω → (Fin M → Bool × Bool)` (`gm k`, `gf k`) be the genotypes of the
mother and the father and `T^m_k, T^f_k : Ω → (Fin M → Bool)` (`Tm k`, `Tf k`) the alleles they
transmit to the child at each locus. A genotype at one locus is an ordered pair of alleles, with
`true` the counted allele. The child's score is `S^c_k = ∑_j β_j (T^m_{k,j} + T^f_{k,j})`,
counting `true` as `1` and `false` as `0`, the parents' scores are
`S^m_k = ∑_j β_j a(g^m_{k,j})` and `S^f_k = ∑_j β_j a(g^f_{k,j})`, where `a(g)` is the number of
copies of `true` in a genotype `g` at one locus, and the mid-parent score is
`S_MP,k = (S^m_k + S^f_k) / 2`. Assume that the families `(g^m_k, g^f_k, T^m_k, T^f_k)` are
independent and identically distributed, that those of family `0` are measurable, and Mendelian
segregation in family `0`: for all genotypes `x, y` with `P(g^m_0 = x, g^f_0 = y) ≠ 0` and every
locus `j`, under `P` conditioned on `g^m_0 = x, g^f_0 = y`, the mother transmits each of the two
alleles of `x j` with probability `1/2` (`T^m_{0,j}` has law `transmit (x j)`), and the father
each of those of `y j` (`T^f_{0,j}` has law `transmit (y j)`). Assume also that
`S^c_0 - S_MP,0` and `S_MP,0` have positive variance. Let `t_n = D̄_n / (s_{D,n} / √n)` be the
pTDT statistic of the first `n` families, where `D_k = (S^c_k - S_MP,k) / s_n` for `k < n`, `s_n`
is the sample standard deviation (divisor `n - 1`) of `S_MP,0, …, S_MP,n-1`, `D̄_n` and `s_{D,n}`
are the mean and the sample standard deviation (divisor `n - 1`) of `D_0, …, D_{n-1}`, and a
division by `0` gives `0`. Then `t_n` converges in distribution, as `n → ∞`, to a random
variable `Z` (on any probability space) with the standard normal law `N(0, 1)`.

Source: derived here, from `offspring_polygenicScore_mendelian_expectation` (in the module
`Domains.Biology.StatisticalGenetics.PolygenicTransmission`) and the central limit theorem, for
the pTDT statistic of D. J. Weiner, E. M. Wigdor, S. Ripke et al., "Polygenic transmission
disequilibrium confirms that common and rare variation act additively to create risk for autism
spectrum disorders", Nat. Genet. 49 (2017), Online Methods, "pTDT"; the source evaluates the
statistic as a one-sample `t` test and does not prove a limit law. -/
theorem tendstoInDistribution_ptdtStatistic_of_mendelian {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') {M : ℕ} (β : Fin M → ℝ)
    {gm gf : ℕ → Ω → Fin M → Bool × Bool} {Tm Tf : ℕ → Ω → Fin M → Bool}
    (hind : iIndepFun (fun k ω => (gm k ω, gf k ω, Tm k ω, Tf k ω)) P)
    (hident : ∀ k, IdentDistrib (fun ω => (gm k ω, gf k ω, Tm k ω, Tf k ω))
      (fun ω => (gm 0 ω, gf 0 ω, Tm 0 ω, Tf 0 ω)) P P)
    (hgm : Measurable (gm 0)) (hgf : Measurable (gf 0))
    (hTm : Measurable (Tm 0)) (hTf : Measurable (Tf 0))
    (hmendm : ∀ x y, P {ω | gm 0 ω = x ∧ gf 0 ω = y} ≠ 0 → ∀ j,
      HasLaw (fun ω => Tm 0 ω j) (transmit (x j)).toMeasure (P[|{ω | gm 0 ω = x ∧ gf 0 ω = y}]))
    (hmendf : ∀ x y, P {ω | gm 0 ω = x ∧ gf 0 ω = y} ≠ 0 → ∀ j,
      HasLaw (fun ω => Tf 0 ω j) (transmit (y j)).toMeasure (P[|{ω | gm 0 ω = x ∧ gf 0 ω = y}]))
    (hvarX : 0 < Var[fun ω => polygenicScore β (fun j => (Tm 0 ω j, Tf 0 ω j)) -
      midParentScore β (gm 0 ω) (gf 0 ω); P])
    (hvarY : 0 < Var[fun ω => midParentScore β (gm 0 ω) (gf 0 ω); P]) :
    TendstoInDistribution
      (fun n ω => ptdtStatistic (fun i : Fin n => polygenicScore β (fun j => (Tm i ω j, Tf i ω j)))
        (fun i => polygenicScore β (gm i ω)) (fun i => polygenicScore β (gf i ω)))
      atTop Z (fun _ => P) P' := by
  -- The scores of a family are a function of its genotypes and transmitted alleles.
  set Φ : (Fin M → Bool × Bool) × (Fin M → Bool × Bool) × (Fin M → Bool) × (Fin M → Bool) →
      ℝ × ℝ × ℝ := fun p =>
    (polygenicScore β (fun j => (p.2.2.1 j, p.2.2.2 j)), polygenicScore β p.1,
      polygenicScore β p.2.1) with hΦ_def
  have hΦ : Measurable Φ := measurable_of_countable Φ
  have hmean := (offspring_polygenicScore_mendelian_expectation β hgm hgf hTm hTf hmendm
    hmendf).2.1
  refine tendstoInDistribution_ptdtStatistic hZ (C := fun k ω => (Φ (gm k ω, gf k ω, Tm k ω,
    Tf k ω)).1) (Mo := fun k ω => (Φ (gm k ω, gf k ω, Tm k ω, Tf k ω)).2.1)
    (Fa := fun k ω => (Φ (gm k ω, gf k ω, Tm k ω, Tf k ω)).2.2)
    (hind.comp (fun _ => Φ) fun _ => hΦ) (fun k => (hident k).comp hΦ) ?_ ?_ ?_
  · simpa [Φ, midParentScore] using hmean
  · simpa [Φ, midParentScore] using hvarX
  · simpa [Φ, midParentScore] using hvarY

end Asymptotics

end Domains.Biology.StatisticalGenetics.PolygenicTransmissionDisequilibrium
