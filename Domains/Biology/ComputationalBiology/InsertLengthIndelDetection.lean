/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BinomialPoissonLimit
public import MathlibExt.Probability.Distributions.GaussianErf
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.Distributions.CochranIndependence

/-!
# Sampling and covering probabilities for insert-length detection of indels

Paired-end inserts of a Gaussian library `N(μ, s²)` are aligned to a reference genome; an
insertion or deletion structural variant (ISV, DSV) of size `δ` shifts the apparent length of
every insert spanning its site. Wendl and Wilson (2009) combine two ingredients.

* **Sampling.** In the null model `IsNullModel` the number `K` of spanning inserts is independent
  of their i.i.d. `N(μ, s²)` apparent lengths. Given `K = k ≥ 1`, the mean apparent length
  `meanLength K L` has the law `N(μ, s² / k)` (`hasLaw_meanLength_cond`), so it lies in
  `[μ - δ, μ + δ]` with conditional probability `erf (δ √k / (s √2))` and is at most `μ + δ`, or at
  least `μ - δ`, with conditional probability `(1 + erf (δ √k / (s √2))) / 2`.
* **Covering.** An insert of length `l` spans the site with probability `max (l - m) 0 / G` for a
  homozygous and `max (l - m) 0 / (2G)` for a heterozygous variant (`spanProb`), where `G` is the
  haploid genome length and `m` is `2r` for a DSV and `2r + δ` for an ISV with reads of length `r`
  (`minLength`). Integrating over the Gaussian lengths gives `coverProb`, with the closed form
  `coverProb_eq`, and the binomial number of covering inserts among `N` inserts has Poisson
  limits `tendsto_binomial_coverProb_poisson`.

The probability of the event `C` that the sample mean falls in the confidence interval is
`P(C) = ∑_{k ≥ 0} P(K = k) P(C | K = k)` (`measureReal_eq_tsum_cond`). For a Poisson number of
spanning inserts this is `confidenceProbTwoTailed` or `confidenceProbOneTailed`, a sum from
`k = 0` whose `k = 0` term uses the sampling probabilities at `k = 0`: `0` for the two-tailed and
`1 / 2` for each one-tailed interval. The false-positive rates `1 - P(C)` of the standard model
(one-tailed intervals with the type-specific `m`) and of the symmetric model (the two-tailed
interval with `m = 2r`) are `falsePositiveStandard` and `falsePositiveSymmetric`.

## Main results

* `hasLaw_meanLength_cond`, `cond_real_meanLength_mem_Icc`, `cond_real_meanLength_le`,
  `cond_real_le_meanLength` (sampling probabilities, Theorem 1).
* `coverProb_eq`, `tendsto_binomial_coverProb_poisson` (covering, Lemma 2 and Theorem 3).
* `measureReal_eq_tsum_cond`, `measureReal_eq_tsum_poisson`, `measureReal_twoTailed_eq`,
  `measureReal_oneTailed_le_eq`, `measureReal_oneTailed_ge_eq` (false positives, Theorem 4).
* `falsePositiveSymmetric_eq`, `falsePositiveStandard_deletion_eq`,
  `falsePositiveStandard_insertion_eq` (Corollaries 5 and 6).
* `samplingProbTwoTailed_zero`, `samplingProbOneTailed_zero`,
  `confidenceProbOneTailed_eq_add`, `confidenceProbTwoTailed_eq_tsum_succ` (the `k = 0` term).

## References

* M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
  variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal unitInterval

namespace Domains.Biology.ComputationalBiology.InsertLengthIndelDetection

/-- **Type of an indel structural variant.** An indel structural variant is an insertion (ISV)
or a deletion (DSV) of a segment of the subject genome relative to the reference genome.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Background, Fig. 1 and
Table 1 (ISV, DSV). -/
inductive IndelType where
  | insertion
  | deletion
  deriving DecidableEq

/-- **Zygosity of a structural variant.** A structural variant is homozygous (`Hm`) or
heterozygous (`Ht`).

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Table 1 and Lemma 2
(`Hm`, `Ht`). -/
inductive Zygosity where
  | homozygous
  | heterozygous
  deriving DecidableEq

/-- **Minimum admissible insert length.** For read length `r` and variant size `δ`,
`minLength r δ deletion = 2r` and `minLength r δ insertion = 2r + δ`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Lemma 2, Eq. (5), and
Methods, Proof of Lemma 2. -/
def minLength (r δ : ℝ) : IndelType → ℝ
  | .insertion => 2 * r + δ
  | .deletion => 2 * r

/-- **Denominator of the covering probability.** For a haploid genome length `G`,
`coverDenominator G homozygous = G` and `coverDenominator G heterozygous = 2G`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Lemma 2, Eq. (4), and
Methods, Proof of Lemma 2. -/
def coverDenominator (G : ℝ) : Zygosity → ℝ
  | .homozygous => G
  | .heterozygous => 2 * G

/-- **Bernoulli covering probability of an insert of given length.** For a haploid genome length
`G`, a minimum admissible insert length `m`, a zygosity `z` and an insert length `l`,
`spanProb G m z l = max (l - m) 0 / coverDenominator G z`: for `l ≥ m` this is `(l - m) / G`
(homozygous) or `(l - m) / (2G)` (heterozygous), and for `l < m` it is `0`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Lemma 2, Eq. (4). -/
noncomputable def spanProb (G m : ℝ) (z : Zygosity) (l : ℝ) : ℝ :=
  max (l - m) 0 / coverDenominator G z

/-- **Covering probability of a random insert.** For a Gaussian library with mean `μ` and
standard deviation `s`, `coverProb G m μ s z = ∫ spanProb G m z l dN(μ, s²)(l)`, the integral of
the covering probability of `spanProb` against the Gaussian law of the insert length `l`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 3,
Eq. (11) and its integral representation. -/
noncomputable def coverProb (G m μ s : ℝ) (z : Zygosity) : ℝ :=
  ∫ l, spanProb G m z l ∂gaussianReal μ (s ^ 2).toNNReal

/-- **Coverage rate.** For `N` processed inserts,
`coverRate N G m μ s z = max (N · coverProb G m μ s z) 0`, as a nonnegative real
(`Real.toNNReal`).

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 3, Eq. (6), and
Methods, Proof of Theorem 3 (`μ = N · P(S)`). -/
noncomputable def coverRate (N : ℕ) (G m μ s : ℝ) (z : Zygosity) : ℝ≥0 :=
  ((N : ℝ) * coverProb G m μ s z).toNNReal

/-- **Closed form of the covering probability.** Let `G`, `m` and `μ` be real numbers, `s > 0`
and `z` a zygosity. Then `coverProb G m μ s z` equals
`(s / √(2π) e^{-(μ - m)² / (2s²)} + (μ - m) (1 + erf ((μ - m) / (s √2))) / 2) / D`, where
`D = coverDenominator G z` is `G` or `2G`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 3, Eqs. (6)–(7), and
Methods, Proof of Theorem 3. -/
theorem coverProb_eq (G m μ : ℝ) {s : ℝ} (hs : 0 < s) (z : Zygosity) :
    coverProb G m μ s z
      = (s / √(2 * π) * rexp (-(μ - m) ^ 2 / (2 * s ^ 2))
        + (μ - m) * (1 + erf ((μ - m) / (s * √2))) / 2) / coverDenominator G z := by
  have hv : (s ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (pow_pos hs 2)).ne'
  have hcoe : (((s ^ 2).toNNReal : ℝ≥0) : ℝ) = s ^ 2 := Real.coe_toNNReal _ (sq_nonneg s)
  have e1 : √(s ^ 2 / (2 * π)) = s / √(2 * π) := by
    rw [sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_sq hs.le]
  have e2 : √(2 * s ^ 2) = s * √2 := by
    rw [mul_comm, sqrt_mul' _ (by norm_num : (0 : ℝ) ≤ 2), sqrt_sq hs.le]
  unfold coverProb spanProb
  rw [integral_div, integral_max_sub_gaussianReal μ m hv, hcoe, e1, e2]

/-- **Poisson limit of the number of covering inserts.** Let `m`, `μ` and `s` be real numbers,
`z` a zygosity, `G n → ∞` haploid genome lengths, `N n` numbers of processed inserts and
`p n ∈ [0, 1]` with `p n = coverProb (G n) m μ s z` for every `n`. If
`N n · coverProb (G n) m μ s z → r`, then for every natural number `k` the probability that the
binomial law with `N n` trials and success probability `p n` gives to `k` tends to the Poisson
probability `e^{-r} rᵏ / k!`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 3 and Methods, Proof
of Theorem 3. -/
theorem tendsto_binomial_coverProb_poisson {N : ℕ → ℕ} {G : ℕ → ℝ} {m μ s : ℝ} {z : Zygosity}
    {p : ℕ → I} {r : ℝ≥0} (hp : ∀ n, (p n : ℝ) = coverProb (G n) m μ s z)
    (hG : Tendsto G atTop atTop)
    (hrate : Tendsto (fun n => (N n : ℝ) * coverProb (G n) m μ s z) atTop (𝓝 r)) (k : ℕ) :
    Tendsto (fun n => (binomial (N n) (p n)).real {k}) atTop
      (𝓝 ((poissonMeasure r).real {k})) := by
  refine tendsto_binomial_real_singleton_poisson ?_ ?_ k
  · have hE : ∀ n, coverProb (G n) m μ s z
        = (∫ l, max (l - m) 0 ∂gaussianReal μ (s ^ 2).toNNReal) / coverDenominator (G n) z :=
      fun n => by
        unfold coverProb spanProb
        rw [integral_div]
    have hD : Tendsto (fun n => coverDenominator (G n) z) atTop atTop := by
      cases z
      · simpa only [coverDenominator] using hG
      · simpa only [coverDenominator] using hG.const_mul_atTop two_pos
    simp only [hp, hE]
    exact tendsto_const_nhds.div_atTop hD
  · simpa only [hp] using hrate

/-- **Mean apparent length of the spanning inserts.** For a number `K ω` of spanning inserts
with apparent lengths `L 0 ω, L 1 ω, …`, `meanLength K L ω = (∑_{i < K ω} L i ω) / K ω`; for
`K ω = 0` it is `0` (division by zero).

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Table 1 and The Sampling
Problem (`ℳ`, the mean length of the inserts spanning the site). -/
noncomputable def meanLength {Ω : Type*} (K : Ω → ℕ) (L : ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range (K ω), L i ω) / K ω

/-- **Null model of the spanning inserts.** Under a measure `P`, a random number `K` of inserts
spanning a candidate site and apparent lengths `L 0, L 1, …` form a null model with library mean
`μ` and standard deviation `s` when `K` and every `L i` are measurable, every `L i` has the
Gaussian law `N(μ, s²)`, the `L i` are mutually independent, and `K` is independent of the
sequence `(L i)ᵢ`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Eq. (1), Theorem 1 (the null
hypothesis `h₀`) and Methods, Proof of Theorem 1. -/
structure IsNullModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (K : Ω → ℕ)
    (L : ℕ → Ω → ℝ) (μ s : ℝ) : Prop where
  measurable_K : Measurable K
  measurable_L : ∀ i, Measurable (L i)
  hasLaw_L : ∀ i, HasLaw (L i) (gaussianReal μ (s ^ 2).toNNReal) P
  iIndepFun_L : iIndepFun L P
  indepFun_K : IndepFun K (fun ω i => L i ω) P

/-- If the number `K` of spanning inserts and each real-valued insert length `L i` are
measurable, their sample mean `meanLength K L` is measurable, with value zero when `K = 0`.

Sources: Wendl and Wilson, *Statistical aspects of discerning indel-type structural variation
via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Table 1 and The Sampling Problem
(the mean of the spanning inserts). Measurability of the totalized mean is derived here. -/
theorem measurable_meanLength {Ω : Type*} [MeasurableSpace Ω] {K : Ω → ℕ}
    {L : ℕ → Ω → ℝ} (hK : Measurable K) (hL : ∀ i, Measurable (L i)) :
    Measurable (meanLength K L) := by
  have hg : Measurable fun q : ℕ × Ω => (∑ i ∈ Finset.range q.1, L i q.2) / (q.1 : ℝ) :=
    measurable_from_prod_countable_right fun n => by
      simp only
      fun_prop
  exact hg.comp (hK.prodMk measurable_id)

/-- **Conditional law of the mean apparent length.** Let `P` be a probability measure and
`(K, L)` a null model with library mean `μ` and standard deviation `s`. For `k ≥ 1` with
`P(K = k) ≠ 0`, conditionally on `K = k` the mean apparent length `meanLength K L` has the
Gaussian law `N(μ, s² / k)`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Methods, Proof of Theorem 1
(the mean of `k` lengths is Gaussian with standard deviation `s / √k`). -/
theorem hasLaw_meanLength_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ}
    (h : IsNullModel P K L μ s) {k : ℕ} (hk : 0 < k) (hK : P (K ⁻¹' {k}) ≠ 0) :
    HasLaw (meanLength K L) (gaussianReal μ ((s ^ 2).toNNReal / k)) P[|K ⁻¹' {k}] := by
  have hSm : MeasurableSet (K ⁻¹' {k}) := h.measurable_K (measurableSet_singleton k)
  have hvec : HasLaw (fun ω (i : Fin k) => L i ω)
      (Measure.pi fun _ : Fin k => gaussianReal μ (s ^ 2).toNNReal) P := by
    refine ⟨(measurable_pi_iff.mpr fun i : Fin k => h.measurable_L (i : ℕ)).aemeasurable, ?_⟩
    have hind : iIndepFun (fun i : Fin k => L i) P := h.iIndepFun_L.precomp Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin k =>
      (h.measurable_L (i : ℕ)).aemeasurable).mp hind]
    congr 1
    ext1 i
    exact (h.hasLaw_L i).map_eq
  have hYlaw : HasLaw (fun ω => (∑ i : Fin k, L i ω) / k)
      (gaussianReal μ ((s ^ 2).toNNReal / k)) P :=
    (hasLaw_sampleMean hk μ _).comp hvec
  have hMeas := measurable_meanLength h.measurable_K h.measurable_L
  refine ⟨hMeas.aemeasurable, ?_⟩
  ext B hB
  have hT : MeasurableSet {x : ℕ → ℝ | (∑ i ∈ Finset.range k, x i) / k ∈ B} :=
    (by fun_prop : Measurable fun x : ℕ → ℝ => (∑ i ∈ Finset.range k, x i) / k) hB
  have hEq : K ⁻¹' {k} ∩ meanLength K L ⁻¹' B = K ⁻¹' {k} ∩ (fun ω i => L i ω) ⁻¹'
      {x : ℕ → ℝ | (∑ i ∈ Finset.range k, x i) / k ∈ B} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, meanLength, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [h1] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [h1]⟩
  have hY : (fun ω i => L i ω) ⁻¹' {x : ℕ → ℝ | (∑ i ∈ Finset.range k, x i) / k ∈ B}
      = (fun ω => (∑ i : Fin k, L i ω) / k) ⁻¹' B := by
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, Fin.sum_univ_eq_sum_range (fun i => L i ω) k]
  rw [Measure.map_apply hMeas hB, cond_apply hSm, hEq,
    h.indepFun_K.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k) hT, ← mul_assoc,
    ENNReal.inv_mul_cancel hK (measure_ne_top _ _), one_mul, hY,
    ← Measure.map_apply_of_aemeasurable hYlaw.aemeasurable hB, hYlaw.map_eq]

private theorem div_sqrt_two_mul_sq_div (s δ : ℝ) (hs : 0 < s) {k : ℕ} (hk : 0 < k) :
    δ / √(2 * (((s ^ 2).toNNReal / k : ℝ≥0) : ℝ)) = δ * √k / (s * √2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [NNReal.coe_div, Real.coe_toNNReal _ (sq_nonneg s), NNReal.coe_natCast, mul_div_assoc',
    sqrt_div' _ hk'.le, div_div_eq_mul_div, mul_comm 2, sqrt_mul' _ (by norm_num : (0 : ℝ) ≤ 2),
    sqrt_sq hs.le]

private theorem sq_toNNReal_div_ne_zero {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k) :
    (s ^ 2).toNNReal / k ≠ 0 := by
  exact div_ne_zero (Real.toNNReal_pos.mpr (pow_pos hs 2)).ne' (by exact_mod_cast hk.ne')

/-- **Two-tailed sampling probability.** Let `P` be a probability measure and `(K, L)` a null
model with library mean `μ` and standard deviation `s > 0`. For `k ≥ 1` with `P(K = k) ≠ 0` and
`δ ≥ 0`, conditionally on `K = k` the mean apparent length lies in `[μ - δ, μ + δ]` with
probability `erf (δ √k / (s √2))`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (2). -/
theorem cond_real_meanLength_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ}
    (h : IsNullModel P K L μ s) (hs : 0 < s) {k : ℕ} (hk : 0 < k) (hK : P (K ⁻¹' {k}) ≠ 0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (P[|K ⁻¹' {k}]).real {ω | meanLength K L ω ∈ Icc (μ - δ) (μ + δ)}
      = erf (δ * √k / (s * √2)) := by
  rw [show {ω | meanLength K L ω ∈ Icc (μ - δ) (μ + δ)}
      = meanLength K L ⁻¹' Icc (μ - δ) (μ + δ) from rfl,
    ← map_measureReal_apply (measurable_meanLength h.measurable_K h.measurable_L)
      measurableSet_Icc, (hasLaw_meanLength_cond h hk hK).map_eq,
    gaussianReal_real_Icc_eq_erf μ (sq_toNNReal_div_ne_zero hs hk) hδ,
    div_sqrt_two_mul_sq_div s δ hs hk]

/-- **One-tailed sampling probability for deletions.** Let `P` be a probability measure and
`(K, L)` a null model with library mean `μ` and standard deviation `s > 0`, and let `δ` be real.
For `k ≥ 1` with `P(K = k) ≠ 0`, conditionally on `K = k` the mean apparent length is at most
`μ + δ` with probability `(1 + erf (δ √k / (s √2))) / 2`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (3). -/
theorem cond_real_meanLength_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ}
    (h : IsNullModel P K L μ s) (hs : 0 < s) {k : ℕ} (hk : 0 < k) (hK : P (K ⁻¹' {k}) ≠ 0)
    (δ : ℝ) :
    (P[|K ⁻¹' {k}]).real {ω | meanLength K L ω ≤ μ + δ}
      = (1 + erf (δ * √k / (s * √2))) / 2 := by
  rw [show {ω | meanLength K L ω ≤ μ + δ} = meanLength K L ⁻¹' Iic (μ + δ) from rfl,
    ← map_measureReal_apply (measurable_meanLength h.measurable_K h.measurable_L)
      measurableSet_Iic, (hasLaw_meanLength_cond h hk hK).map_eq,
    gaussianReal_real_Iic_eq_erf μ δ (sq_toNNReal_div_ne_zero hs hk),
    div_sqrt_two_mul_sq_div s δ hs hk]

/-- **One-tailed sampling probability for insertions.** Let `P` be a probability measure and
`(K, L)` a null model with library mean `μ` and standard deviation `s > 0`, and let `δ` be real.
For `k ≥ 1` with `P(K = k) ≠ 0`, conditionally on `K = k` the mean apparent length is at least
`μ - δ` with probability `(1 + erf (δ √k / (s √2))) / 2`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (3). -/
theorem cond_real_le_meanLength {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ}
    (h : IsNullModel P K L μ s) (hs : 0 < s) {k : ℕ} (hk : 0 < k) (hK : P (K ⁻¹' {k}) ≠ 0)
    (δ : ℝ) :
    (P[|K ⁻¹' {k}]).real {ω | μ - δ ≤ meanLength K L ω}
      = (1 + erf (δ * √k / (s * √2))) / 2 := by
  rw [show {ω | μ - δ ≤ meanLength K L ω} = meanLength K L ⁻¹' Ici (μ - δ) from rfl,
    ← map_measureReal_apply (measurable_meanLength h.measurable_K h.measurable_L)
      measurableSet_Ici, (hasLaw_meanLength_cond h hk hK).map_eq,
    gaussianReal_real_Ici_eq_erf μ δ (sq_toNNReal_div_ne_zero hs hk),
    div_sqrt_two_mul_sq_div s δ hs hk]

/-- **Two-tailed sampling probability function.** For a standard deviation `s`, a variant size
`δ` and a number `k` of spanning inserts, `samplingProbTwoTailed s δ k = erf (δ √k / (s √2))`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (2). -/
noncomputable def samplingProbTwoTailed (s δ : ℝ) (k : ℕ) : ℝ :=
  erf (δ * √k / (s * √2))

/-- **One-tailed sampling probability function.** For a standard deviation `s`, a variant size
`δ` and a number `k` of spanning inserts,
`samplingProbOneTailed s δ k = (1 + erf (δ √k / (s √2))) / 2`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (3). -/
noncomputable def samplingProbOneTailed (s δ : ℝ) (k : ℕ) : ℝ :=
  (1 + erf (δ * √k / (s * √2))) / 2

/-- **Two-tailed confidence probability.** For a Poisson rate `rate`, a standard deviation `s`
and a variant size `δ`, `confidenceProbTwoTailed rate s δ` is the sum over `k ≥ 0` of
`e^{-rate} rateᵏ / k!` times `samplingProbTwoTailed s δ k`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and
Corollary 6; the sum here is the full Poisson series over all `k ≥ 0`, as on the roadmap page,
not truncated after the `N + 1` terms of Eq. (8) from `k = 0` (Methods, Numerical Methods). -/
noncomputable def confidenceProbTwoTailed (rate : ℝ≥0) (s δ : ℝ) : ℝ :=
  ∑' k, (poissonMeasure rate).real {k} * samplingProbTwoTailed s δ k

/-- **One-tailed confidence probability.** For a Poisson rate `rate`, a standard deviation `s`
and a variant size `δ`, `confidenceProbOneTailed rate s δ` is the sum over `k ≥ 0` of
`e^{-rate} rateᵏ / k!` times `samplingProbOneTailed s δ k`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and
Corollary 5; the sum here is the full Poisson series over all `k ≥ 0`, as on the roadmap page,
not truncated after the `N + 1` terms of Eq. (8) from `k = 0` (Methods, Numerical Methods). -/
noncomputable def confidenceProbOneTailed (rate : ℝ≥0) (s δ : ℝ) : ℝ :=
  ∑' k, (poissonMeasure rate).real {k} * samplingProbOneTailed s δ k

/-- **False-positive rate of the standard model.** For `N` processed inserts, haploid genome
length `G`, read length `r`, library mean `μ`, standard deviation `s`, variant size `δ`, indel
type `t` and zygosity `z`, `falsePositiveStandard N G r μ s δ t z` is `1` minus
`confidenceProbOneTailed` at the rate `coverRate N G (minLength r δ t) μ s z`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4 (`α = 1 - P(C)`)
and Corollary 5; here `P(C)` is the full Poisson series `confidenceProbOneTailed` over all
`k ≥ 0`, as on the roadmap page, not truncated after the `N + 1` terms of Eq. (8) from `k = 0`
(Methods, Numerical Methods). -/
noncomputable def falsePositiveStandard (N : ℕ) (G r μ s δ : ℝ) (t : IndelType)
    (z : Zygosity) : ℝ :=
  1 - confidenceProbOneTailed (coverRate N G (minLength r δ t) μ s z) s δ

/-- **False-positive rate of the symmetric model.** For `N` processed inserts, haploid genome
length `G`, read length `r`, library mean `μ`, standard deviation `s`, variant size `δ` and
zygosity `z`, `falsePositiveSymmetric N G r μ s δ z` is `1` minus `confidenceProbTwoTailed` at
the rate `coverRate N G (2r) μ s z`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4 (`α = 1 - P(C)`)
and Corollary 6; here `P(C)` is the full Poisson series `confidenceProbTwoTailed` over all
`k ≥ 0`, as on the roadmap page, not truncated after the `N + 1` terms of Eq. (8) from `k = 0`
(Methods, Numerical Methods). -/
noncomputable def falsePositiveSymmetric (N : ℕ) (G r μ s δ : ℝ) (z : Zygosity) : ℝ :=
  1 - confidenceProbTwoTailed (coverRate N G (2 * r) μ s z) s δ

/-- **Two-tailed sampling probability with no spanning insert.** For every `s` and `δ`,
`samplingProbTwoTailed s δ 0 = 0`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (2),
Theorem 4, Eq. (8), and Methods, Numerical Methods (the `N + 1` terms of Eq. (8), from `k = 0`).
-/
theorem samplingProbTwoTailed_zero (s δ : ℝ) : samplingProbTwoTailed s δ 0 = 0 := by
  simp [samplingProbTwoTailed, erf_zero]

/-- **One-tailed sampling probability with no spanning insert.** For every `s` and `δ`,
`samplingProbOneTailed s δ 0 = 1 / 2`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 1, Eq. (3),
Theorem 4, Eq. (8), and Methods, Numerical Methods (the `N + 1` terms of Eq. (8), from `k = 0`).
-/
theorem samplingProbOneTailed_zero (s δ : ℝ) : samplingProbOneTailed s δ 0 = 1 / 2 := by
  simp [samplingProbOneTailed, erf_zero]

private theorem summable_poisson_mul {rate : ℝ≥0} {s : ℕ → ℝ} (hs : ∀ k, |s k| ≤ 1) :
    Summable fun k => (poissonMeasure rate).real {k} * s k := by
  have hP : Summable fun k => (poissonMeasure rate).real {k} := by
    simp only [poissonMeasure_real_singleton]
    exact (hasSum_one_poissonMeasure rate).summable
  refine Summable.of_norm_bounded hP fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  exact mul_le_of_le_one_right measureReal_nonneg (hs k)

/-- **The `k = 0` term of the one-tailed confidence probability.** For every rate `rate`,
standard deviation `s` and variant size `δ`, `confidenceProbOneTailed rate s δ` equals
`e^{-rate} / 2` plus the sum over `k ≥ 1` of `e^{-rate} rateᵏ / k!` times
`samplingProbOneTailed s δ k`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and
Methods, Numerical Methods (the `N + 1` terms of Eq. (8), from `k = 0`). -/
theorem confidenceProbOneTailed_eq_add (rate : ℝ≥0) (s δ : ℝ) :
    confidenceProbOneTailed rate s δ
      = (poissonMeasure rate).real {0} / 2
        + ∑' k, (poissonMeasure rate).real {k + 1} * samplingProbOneTailed s δ (k + 1) := by
  have hs : ∀ k, |samplingProbOneTailed s δ k| ≤ 1 := fun k => by
    have := erf_mem_Icc (δ * √k / (s * √2))
    rw [samplingProbOneTailed, abs_le]
    constructor <;> linarith [this.1, this.2]
  rw [confidenceProbOneTailed, (summable_poisson_mul hs).tsum_eq_zero_add,
    samplingProbOneTailed_zero]
  ring

/-- **The `k = 0` term of the two-tailed confidence probability vanishes.** For every rate
`rate`, standard deviation `s` and variant size `δ`, `confidenceProbTwoTailed rate s δ` equals the
sum over `k ≥ 1` of `e^{-rate} rateᵏ / k!` times `samplingProbTwoTailed s δ k`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and
Methods, Numerical Methods (the `N + 1` terms of Eq. (8), from `k = 0`). -/
theorem confidenceProbTwoTailed_eq_tsum_succ (rate : ℝ≥0) (s δ : ℝ) :
    confidenceProbTwoTailed rate s δ
      = ∑' k, (poissonMeasure rate).real {k + 1} * samplingProbTwoTailed s δ (k + 1) := by
  have hs : ∀ k, |samplingProbTwoTailed s δ k| ≤ 1 := fun k => by
    have := erf_mem_Icc (δ * √k / (s * √2))
    rw [samplingProbTwoTailed, abs_le]
    exact ⟨this.1, this.2⟩
  rw [confidenceProbTwoTailed, (summable_poisson_mul hs).tsum_eq_zero_add,
    samplingProbTwoTailed_zero, mul_zero, zero_add]

/-- **Law of total probability over the number of spanning inserts.** Let `P` be a probability
measure, `K` a measurable number of spanning inserts and `C` a measurable event. Then
`P(C) = ∑_{k ≥ 0} P(K = k) P(C | K = k)`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and
Methods, Proof of Theorem 4. -/
theorem measureReal_eq_tsum_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} (hK : Measurable K) {C : Set Ω}
    (hC : MeasurableSet C) :
    P.real C = ∑' k, P.real (K ⁻¹' {k}) * (P[|K ⁻¹' {k}]).real C := by
  have hdisj : Pairwise (Function.onFun Disjoint fun k => K ⁻¹' {k} ∩ C) := fun i j hij =>
    Disjoint.mono inter_subset_left inter_subset_left
      ((disjoint_singleton.mpr hij).preimage K)
  have hU : ⋃ k, K ⁻¹' {k} ∩ C = C := by
    ext ω
    simp
  have hmeas : ∀ k, MeasurableSet (K ⁻¹' {k} ∩ C) :=
    fun k => (hK (measurableSet_singleton k)).inter hC
  have h1 : P C = ∑' k, P (K ⁻¹' {k} ∩ C) := by
    rw [← measure_iUnion hdisj hmeas, hU]
  rw [measureReal_def, h1, ENNReal.tsum_toReal_eq fun k => measure_ne_top _ _]
  congr 1
  ext k
  rw [← cond_mul_eq_inter (hK (measurableSet_singleton k)), ENNReal.toReal_mul, measureReal_def,
    measureReal_def, mul_comm]

/-- **Total probability with a Poisson number of spanning inserts.** Let `P` be a probability
measure, `K` a measurable number of spanning inserts with the Poisson law of rate `rate`, `C` a
measurable event and `c k` real numbers with `P(C | K = k) = c k` whenever `P(K = k) ≠ 0`. Then
`P(C) = ∑_{k ≥ 0} (e^{-rate} rateᵏ / k!) c k`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorems 3 and 4, Eq. (8). -/
theorem measureReal_eq_tsum_poisson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {rate : ℝ≥0} (hK : HasLaw K (poissonMeasure rate) P)
    (hKm : Measurable K) {C : Set Ω} (hC : MeasurableSet C) {c : ℕ → ℝ}
    (hc : ∀ k, P (K ⁻¹' {k}) ≠ 0 → (P[|K ⁻¹' {k}]).real C = c k) :
    P.real C = ∑' k, (poissonMeasure rate).real {k} * c k := by
  rw [measureReal_eq_tsum_cond hKm hC]
  congr 1
  ext k
  have hpk : P.real (K ⁻¹' {k}) = (poissonMeasure rate).real {k} := by
    rw [← hK.map_eq, map_measureReal_apply hKm (measurableSet_singleton k)]
  by_cases h0 : P (K ⁻¹' {k}) = 0
  · have hz : P.real (K ⁻¹' {k}) = 0 := by simp [measureReal_def, h0]
    rw [hz, ← hpk, hz, zero_mul, zero_mul]
  · rw [hc k h0, hpk]

private theorem cond_real_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S C C' : Set Ω}
    (hS : MeasurableSet S) (h : S ∩ C = S ∩ C') : (P[|S]).real C = (P[|S]).real C' := by
  rw [measureReal_def, measureReal_def, cond_apply hS, cond_apply hS, h]

/-- **Confidence probability of the two-tailed interval.** Let `P` be a probability measure and
`(K, L)` a null model with library mean `μ` and standard deviation `s > 0`, with `K` Poisson of
rate `rate`, and let `δ ≥ 0`. Then the event that at least one insert spans the site and the mean
apparent length lies in `[μ - δ, μ + δ]` has probability `confidenceProbTwoTailed rate s δ`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and
Corollary 6. -/
theorem measureReal_twoTailed_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ}
    (h : IsNullModel P K L μ s) (hs : 0 < s) {δ : ℝ} (hδ : 0 ≤ δ) {rate : ℝ≥0}
    (hK : HasLaw K (poissonMeasure rate) P) :
    P.real {ω | 0 < K ω ∧ meanLength K L ω ∈ Icc (μ - δ) (μ + δ)}
      = confidenceProbTwoTailed rate s δ := by
  have hM := measurable_meanLength h.measurable_K h.measurable_L
  have hCm : MeasurableSet {ω | 0 < K ω ∧ meanLength K L ω ∈ Icc (μ - δ) (μ + δ)} :=
    (h.measurable_K measurableSet_Ioi).inter (hM measurableSet_Icc)
  refine measureReal_eq_tsum_poisson hK h.measurable_K hCm fun k hk0 => ?_
  have hSm : MeasurableSet (K ⁻¹' {k}) := h.measurable_K (measurableSet_singleton k)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [samplingProbTwoTailed_zero, cond_real_congr (C' := ∅) hSm ?_, measureReal_empty]
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      mem_empty_iff_false, and_false, iff_false, not_and]
    intro h0 hpos
    omega
  · rw [cond_real_congr (C' := {ω | meanLength K L ω ∈ Icc (μ - δ) (μ + δ)}) hSm ?_,
      cond_real_meanLength_mem_Icc h hs hk hk0 hδ, samplingProbTwoTailed]
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega, h2⟩

/-- **Confidence probability of the one-tailed interval for deletions.** Let `P` be a probability
measure and `(K, L)` a null model with library mean `μ` and standard deviation `s > 0`, with `K`
Poisson of rate `rate`, and let `δ` be real. Let `C` be a measurable event such that, whenever
`K ≥ 1`, `C` holds exactly when the mean apparent length is at most `μ + δ`, and such that
`P(C | K = 0) = 1 / 2` if `P(K = 0) ≠ 0`. Then `P(C) = confidenceProbOneTailed rate s δ`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and
Corollary 5 (the interval `ℳ ≤ λ + δ`). -/
theorem measureReal_oneTailed_le_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ}
    (h : IsNullModel P K L μ s) (hs : 0 < s) (δ : ℝ) {rate : ℝ≥0}
    (hK : HasLaw K (poissonMeasure rate) P) {C : Set Ω} (hC : MeasurableSet C)
    (hpos : ∀ ω, 0 < K ω → (ω ∈ C ↔ meanLength K L ω ≤ μ + δ))
    (hzero : P (K ⁻¹' {0}) ≠ 0 → (P[|K ⁻¹' {0}]).real C = 1 / 2) :
    P.real C = confidenceProbOneTailed rate s δ := by
  refine measureReal_eq_tsum_poisson hK h.measurable_K hC fun k hk0 => ?_
  have hSm : MeasurableSet (K ⁻¹' {k}) := h.measurable_K (measurableSet_singleton k)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [samplingProbOneTailed_zero, hzero hk0]
  · rw [cond_real_congr (C' := {ω | meanLength K L ω ≤ μ + δ}) hSm ?_,
      cond_real_meanLength_le h hs hk hk0 δ, samplingProbOneTailed]
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hpos ω (by omega)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hpos ω (by omega)).mpr h2⟩

/-- **Confidence probability of the one-tailed interval for insertions.** Let `P` be a
probability measure and `(K, L)` a null model with library mean `μ` and standard deviation
`s > 0`, with `K` Poisson of rate `rate`, and let `δ` be real. Let `C` be a measurable event such
that, whenever `K ≥ 1`, `C` holds exactly when the mean apparent length is at least `μ - δ`, and
such that `P(C | K = 0) = 1 / 2` if `P(K = 0) ≠ 0`. Then `P(C) = confidenceProbOneTailed rate s δ`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4, Eq. (8), and
Corollary 5 (the interval `λ - δ ≤ ℳ`). -/
theorem measureReal_oneTailed_ge_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {μ s : ℝ}
    (h : IsNullModel P K L μ s) (hs : 0 < s) (δ : ℝ) {rate : ℝ≥0}
    (hK : HasLaw K (poissonMeasure rate) P) {C : Set Ω} (hC : MeasurableSet C)
    (hpos : ∀ ω, 0 < K ω → (ω ∈ C ↔ μ - δ ≤ meanLength K L ω))
    (hzero : P (K ⁻¹' {0}) ≠ 0 → (P[|K ⁻¹' {0}]).real C = 1 / 2) :
    P.real C = confidenceProbOneTailed rate s δ := by
  refine measureReal_eq_tsum_poisson hK h.measurable_K hC fun k hk0 => ?_
  have hSm : MeasurableSet (K ⁻¹' {k}) := h.measurable_K (measurableSet_singleton k)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [samplingProbOneTailed_zero, hzero hk0]
  · rw [cond_real_congr (C' := {ω | μ - δ ≤ meanLength K L ω}) hSm ?_,
      cond_real_le_meanLength h hs hk hk0 δ, samplingProbOneTailed]
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hpos ω (by omega)).mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (hpos ω (by omega)).mpr h2⟩

/-- **Symmetric-model false-positive rate in the null model.** Let `P` be a probability measure and
`(K, L)` a null model with library mean `μ` and standard deviation `s > 0`, with `K` Poisson of rate
`coverRate N G (2r) μ s z`, and let `δ ≥ 0`. Then `1 - P(C)`, for `C` the event that at least one
insert spans the site and the mean apparent length lies in `[μ - δ, μ + δ]`, equals
`falsePositiveSymmetric N G r μ s δ z`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4 and Corollary 6. -/
theorem falsePositiveSymmetric_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {N : ℕ} {G r μ s δ : ℝ}
    {z : Zygosity} (h : IsNullModel P K L μ s) (hs : 0 < s) (hδ : 0 ≤ δ)
    (hK : HasLaw K (poissonMeasure (coverRate N G (2 * r) μ s z)) P) :
    1 - P.real {ω | 0 < K ω ∧ meanLength K L ω ∈ Icc (μ - δ) (μ + δ)}
      = falsePositiveSymmetric N G r μ s δ z := by
  rw [measureReal_twoTailed_eq h hs hδ hK, falsePositiveSymmetric]

/-- **Standard-model false-positive rate for deletions in the null model.** Let `P` be a probability
measure and `(K, L)` a null model with library mean `μ` and standard deviation `s > 0`, with `K`
Poisson of rate `coverRate N G (minLength r δ deletion) μ s z`. Let `C` be a measurable event such
that, whenever `K ≥ 1`, `C` holds exactly when the mean apparent length is at most `μ + δ`, and such
that `P(C | K = 0) = 1 / 2` if `P(K = 0) ≠ 0`. Then
`1 - P(C) = falsePositiveStandard N G r μ s δ deletion z`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4 and Corollary 5. -/
theorem falsePositiveStandard_deletion_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {N : ℕ} {G r μ s δ : ℝ}
    {z : Zygosity} (h : IsNullModel P K L μ s) (hs : 0 < s)
    (hK : HasLaw K (poissonMeasure (coverRate N G (minLength r δ .deletion) μ s z)) P)
    {C : Set Ω} (hC : MeasurableSet C)
    (hpos : ∀ ω, 0 < K ω → (ω ∈ C ↔ meanLength K L ω ≤ μ + δ))
    (hzero : P (K ⁻¹' {0}) ≠ 0 → (P[|K ⁻¹' {0}]).real C = 1 / 2) :
    1 - P.real C = falsePositiveStandard N G r μ s δ .deletion z := by
  rw [measureReal_oneTailed_le_eq h hs δ hK hC hpos hzero, falsePositiveStandard]

/-- **Standard-model false-positive rate for insertions in the null model.** Let `P` be a
probability measure and `(K, L)` a null model with library mean `μ` and standard deviation `s > 0`,
with `K` Poisson of rate `coverRate N G (minLength r δ insertion) μ s z`. Let `C` be a measurable
event such that, whenever `K ≥ 1`, `C` holds exactly when the mean apparent length is at least
`μ - δ`, and such that `P(C | K = 0) = 1 / 2` if `P(K = 0) ≠ 0`. Then
`1 - P(C) = falsePositiveStandard N G r μ s δ insertion z`.

Source: M. C. Wendl and R. K. Wilson, *Statistical aspects of discerning indel-type structural
variation via DNA sequence alignment*, BMC Genomics 10 (2009), 359, Theorem 4 and Corollary 5. -/
theorem falsePositiveStandard_insertion_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → ℕ} {L : ℕ → Ω → ℝ} {N : ℕ} {G r μ s δ : ℝ}
    {z : Zygosity} (h : IsNullModel P K L μ s) (hs : 0 < s)
    (hK : HasLaw K (poissonMeasure (coverRate N G (minLength r δ .insertion) μ s z)) P)
    {C : Set Ω} (hC : MeasurableSet C)
    (hpos : ∀ ω, 0 < K ω → (ω ∈ C ↔ μ - δ ≤ meanLength K L ω))
    (hzero : P (K ⁻¹' {0}) ≠ 0 → (P[|K ⁻¹' {0}]).real C = 1 / 2) :
    1 - P.real C = falsePositiveStandard N G r μ s δ .insertion z := by
  rw [measureReal_oneTailed_ge_eq h hs δ hK hC hpos hzero, falsePositiveStandard]

end Domains.Biology.ComputationalBiology.InsertLengthIndelDetection
