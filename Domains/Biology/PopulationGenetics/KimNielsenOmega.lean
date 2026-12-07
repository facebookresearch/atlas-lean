/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import MathlibExt.Probability.Statistics.CentralizedConcordance
public import MathlibExt.Probability.Statistics.SampleCorrelation

/-!
# Kim–Nielsen ω statistic for the LD signature of a selective sweep

A sample of `n` haplotypes at sites `σ` is a map `h : Fin n → σ → Bool`, where `h k i` is the
allele (`true` or `false`) of haplotype `k` at site `i`. For two sites, `gameteFreq h i j` is the
table of the four allele-pair frequencies and `rSq h i j` is the linkage-disequilibrium measure
`r²`: the square of `D = x_AB x_ab − x_Ab x_aB` (`linkageDiseq` of the table) divided by the
product `p_A p_a p_B p_b` of the allele frequencies at the two sites. It equals the squared sample
Pearson correlation of the two `0/1` allele indicators. A site carrying a single allele has
`r² = 0` with every site.

For a window of `S` sites in physical order, `Fin S`, and pairwise LD values
`r2 : Fin S → Fin S → ℝ`, a split `ℓ` separates the first `ℓ` sites, `leftSites S ℓ`, from the
others, `rightSites S ℓ`; in the source's numbering from `1` these are `L = {1, …, ℓ}` and
`R = {ℓ + 1, …, S}`. The Kim–Nielsen statistic `omega r2 ℓ` is the mean of `r2 i j` over the
`C(ℓ, 2) + C(S − ℓ, 2)` pairs `i < j` on one side of the split divided by its mean over the
`ℓ (S − ℓ)` pairs straddling it, and `omegaMax r2` is the maximum over the splits
`ℓ ∈ {2, …, S − 2}`. Only the values `r2 i j` with `i < j` enter (`omega_congr`). The statistic
of a sample `h` is `omega (rSq h) ℓ`.

## Main results

* `rSq_nonneg`, `rSq_le_one`, `rSq_comm`, `rSq_self`, `rSq_eq_zero_of_forall_eq`: `0 ≤ r² ≤ 1`,
  `r²` is symmetric, a site carrying both alleles has `r² = 1` with itself, and a site carrying a
  single allele has `r² = 0` with every site. The bound comes from `linkageDiseq_sq_le`,
  `D² ≤ p_A p_a p_B p_b` for every gamete table with nonnegative entries.
* `rSq_eq_empiricalPearson_sq`, `rSq_eq_sampleCorrSq`: `r²` is the square of the
  `empiricalPearson` coefficient of the corresponding rows of `alleleMatrix h`, and it is the
  `sampleCorrSq` of the two indicator sequences, for every sample size.
* `withinSum_add_acrossSum`: the same-side pairs and the straddling pairs are all pairs `i < j`.
* `omega_congr`: `ω` depends only on the values `r2 i j` with `i < j`.
* `omega_eq_one_of_forall_eq`: equal nonzero LD on all pairs gives `ω = 1` at every admissible
  split.
* `omega_le_omega`: raising LD on same-side pairs and lowering it on straddling pairs does not
  decrease `ω`, when the same-side LD is nonnegative and the straddling sum stays positive;
  `div_le_omega`: at an admissible split with positive straddling sum, same-side LD at least
  `a ≥ 0` and straddling LD at most `b` give `ω ≥ a / b`.
* `omega_const_mul`, `omega_nonneg`, `omega_rSq_nonneg`, `omega_eq_zero_of_acrossSum_eq_zero`:
  invariance under rescaling by a nonzero factor, nonnegativity for nonnegative LD, and the
  value `0` when the straddling sum is `0`.
* `omega_reverse`, `omegaMax_reverse`, `omegaMax_rSq_reverse`: reading the window backwards
  turns split `ℓ ≤ S` into split `S − ℓ` and leaves `ω_max` unchanged.
* `omega_le_omegaMax`, `exists_omega_eq_omegaMax`, `omegaMax_eq_zero_of_lt`: `ω_max` bounds `ω`
  at every admissible split and is attained when `S ≥ 4`; for `S < 4` it is `0`.

The calibration of `ω_max` against neutral coalescent simulations and the genealogical account
of why sweeps produce this LD pattern are not formalized.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*,
Genetics 167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed
by simple summary statistics*, equation (1) and the definition of `ω_max` after it.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.KimNielsenOmega

open Finset
open MathlibExt.Biology.PopulationGenetics.Linkage (linkageDiseq alleleFreqFst alleleFreqSnd)
open MathlibExt.Probability.Statistics.CentralizedConcordance (empiricalPearson)
open MathlibExt.Probability.Statistics.SampleCorrelation (sampleCorrSq sampleMean)
open MathlibExt.Probability.Statistics (PCA.sampleCov PCA.sampleCov_apply PCA.colMean)

variable {n S : ℕ} {σ : Type*}

/-! ### Pairwise linkage disequilibrium in a sample -/

/-- **Sample gamete frequencies of two sites.** For a sample `h` of `n` haplotypes, where `h k i` is
the allele (`true` or `false`) of haplotype `k` at site `i`, `gameteFreq h i j g` is the fraction of
haplotypes `k` whose allele pair `(h k i, h k j)` equals `g`: `g.1` is the allele at site `i` and
`g.2` the allele at site `j`. For `n = 0` the division by `n` returns `0`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, where LD is measured between two polymorphic sites of a sample. -/
noncomputable def gameteFreq (h : Fin n → σ → Bool) (i j : σ) (g : Bool × Bool) : ℝ :=
  (∑ k, if (h k i, h k j) = g then (1 : ℝ) else 0) / n

/-- **Squared correlation `r²` of two sites.** With `x = gameteFreq h i j`,
`rSq h i j = D² / (p_A p_a p_B p_b)`, where `D = x_AB x_ab − x_Ab x_aB` is `linkageDiseq x` and
`p_A`, `p_a` (resp. `p_B`, `p_b`) are the frequencies of the alleles `true`, `false` at site `i`
(resp. site `j`). It is the squared sample correlation of the two allele indicators
(`rSq_eq_empiricalPearson_sq`). If one of the two sites carries a single allele, then
`rSq h i j = 0` (`rSq_eq_zero_of_forall_eq` with `rSq_comm`).

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, which measures LD between two polymorphic sites by `r²` (Hill and Robertson
1968). -/
noncomputable def rSq (h : Fin n → σ → Bool) (i j : σ) : ℝ :=
  linkageDiseq (gameteFreq h i j) ^ 2 /
    (alleleFreqFst (gameteFreq h i j) true * alleleFreqFst (gameteFreq h i j) false *
      (alleleFreqSnd (gameteFreq h i j) true * alleleFreqSnd (gameteFreq h i j) false))

/-- **Allele indicator matrix of a sample.** Entry `(i, k)` of `alleleMatrix h` is `1` if haplotype
`k` carries allele `true` at site `i` and `0` otherwise. Its rows, one per site, are the variables
whose `empiricalPearson` correlation squares to `r²`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, which measures LD between two polymorphic sites by `r²` (Hill and Robertson
1968). -/
noncomputable def alleleMatrix (h : Fin n → Fin S → Bool) : Matrix (Fin S) (Fin n) ℝ :=
  Matrix.of fun i k => if h k i then 1 else 0

/-- **Sample gamete frequencies are nonnegative.** Every entry of `gameteFreq h i j` is at least
`0`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem gameteFreq_nonneg (h : Fin n → σ → Bool) (i j : σ) (g : Bool × Bool) :
    0 ≤ gameteFreq h i j g :=
  div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (Nat.cast_nonneg _)

/-- **Sample gamete frequencies sum to one.** For a nonempty sample the four frequencies of
`gameteFreq h i j` add up to `1`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem sum_gameteFreq (h : Fin n → σ → Bool) (i j : σ) (hn : n ≠ 0) :
    ∑ g, gameteFreq h i j g = 1 := by
  simp only [gameteFreq, ← sum_div]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr hn)

/-- **Exchanging the two sites transposes the gamete table.**
`gameteFreq h j i g = gameteFreq h i j g.swap`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem gameteFreq_swap (h : Fin n → σ → Bool) (i j : σ) (g : Bool × Bool) :
    gameteFreq h j i g = gameteFreq h i j g.swap := by
  unfold gameteFreq
  congr 1
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨a, b⟩ := g
  simp only [Prod.swap_prod_mk, Prod.mk.injEq, and_comm]

/-- **The squared disequilibrium is at most the product of the allele frequencies.** For every
gamete table `x` with nonnegative entries, `D² ≤ p_A p_a p_B p_b`, where `D = linkageDiseq x` and
the frequencies are the marginals of `x`; no normalization of `x` is needed. This is what keeps `r²`
at most `1`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, where `r²` (Hill and Robertson 1968) measures LD between two polymorphic sites.
-/
theorem linkageDiseq_sq_le {x : Bool × Bool → ℝ} (hx : ∀ g, 0 ≤ x g) :
    linkageDiseq x ^ 2 ≤ alleleFreqFst x true * alleleFreqFst x false *
      (alleleFreqSnd x true * alleleFreqSnd x false) := by
  simp only [linkageDiseq, alleleFreqFst, alleleFreqSnd, Fintype.sum_bool]
  have h1 := hx (true, true)
  have h2 := hx (true, false)
  have h3 := hx (false, true)
  have h4 := hx (false, false)
  have key : (x (true, true) + x (true, false)) * (x (false, true) + x (false, false)) *
      ((x (true, true) + x (false, true)) * (x (true, false) + x (false, false))) -
      (x (true, true) * x (false, false) - x (true, false) * x (false, true)) ^ 2 =
      4 * (x (true, true) * x (false, false) * (x (true, false) * x (false, true))) +
      (x (true, true) * x (false, false) + x (true, false) * x (false, true)) *
        (x (true, true) * x (false, true) + x (true, false) * x (false, false) +
          (x (true, true) * x (true, false) + x (false, true) * x (false, false))) +
      (x (true, true) * x (false, true) + x (true, false) * x (false, false)) *
        (x (true, true) * x (true, false) + x (false, true) * x (false, false)) := by ring
  have : 0 ≤ 4 * (x (true, true) * x (false, false) * (x (true, false) * x (false, true))) +
      (x (true, true) * x (false, false) + x (true, false) * x (false, true)) *
        (x (true, true) * x (false, true) + x (true, false) * x (false, false) +
          (x (true, true) * x (true, false) + x (false, true) * x (false, false))) +
      (x (true, true) * x (false, true) + x (true, false) * x (false, false)) *
        (x (true, true) * x (true, false) + x (false, true) * x (false, false)) := by positivity
  linarith

/-- **`r²` is nonnegative.** `0 ≤ rSq h i j` for every sample and pair of sites.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem rSq_nonneg (h : Fin n → σ → Bool) (i j : σ) : 0 ≤ rSq h i j := by
  have hx := gameteFreq_nonneg h i j
  unfold rSq
  refine div_nonneg (sq_nonneg _) ?_
  simp only [alleleFreqFst, alleleFreqSnd, Fintype.sum_bool]
  exact mul_nonneg (mul_nonneg (add_nonneg (hx _) (hx _)) (add_nonneg (hx _) (hx _)))
    (mul_nonneg (add_nonneg (hx _) (hx _)) (add_nonneg (hx _) (hx _)))

/-- **`r²` is at most one.** `rSq h i j ≤ 1` for every sample and pair of sites, by
`linkageDiseq_sq_le`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem rSq_le_one (h : Fin n → σ → Bool) (i j : σ) : rSq h i j ≤ 1 := by
  have hx := gameteFreq_nonneg h i j
  refine div_le_one_of_le₀ (linkageDiseq_sq_le hx) ?_
  simp only [alleleFreqFst, alleleFreqSnd, Fintype.sum_bool]
  exact mul_nonneg (mul_nonneg (add_nonneg (hx _) (hx _)) (add_nonneg (hx _) (hx _)))
    (mul_nonneg (add_nonneg (hx _) (hx _)) (add_nonneg (hx _) (hx _)))

/-- **`r²` is symmetric in the two sites.** `rSq h j i = rSq h i j`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem rSq_comm (h : Fin n → σ → Bool) (i j : σ) : rSq h j i = rSq h i j := by
  have hs : gameteFreq h j i = fun g => gameteFreq h i j g.swap :=
    funext (gameteFreq_swap h i j)
  rw [rSq, rSq, hs]
  simp only [linkageDiseq, alleleFreqFst, alleleFreqSnd, Fintype.sum_bool, Prod.swap_prod_mk]
  ring

/-! ### `r²` as a squared sample correlation -/

-- The `0/1` indicator of allele `true`.
private noncomputable def ind (b : Bool) : ℝ := if b then 1 else 0

private theorem ind_mul_self (b : Bool) : ind b * ind b = ind b := by cases b <;> simp [ind]

private theorem gameteFreq_tt (h : Fin n → σ → Bool) (i j : σ) :
    gameteFreq h i j (true, true) = (∑ k, ind (h k i) * ind (h k j)) / n := by
  unfold gameteFreq; congr 1
  refine sum_congr rfl fun k _ => ?_
  cases h k i <;> cases h k j <;> simp [ind]

private theorem gameteFreq_tf (h : Fin n → σ → Bool) (i j : σ) :
    gameteFreq h i j (true, false) = (∑ k, ind (h k i) - ∑ k, ind (h k i) * ind (h k j)) / n := by
  unfold gameteFreq; rw [← sum_sub_distrib]; congr 1
  refine sum_congr rfl fun k _ => ?_
  cases h k i <;> cases h k j <;> simp [ind]

private theorem gameteFreq_ft (h : Fin n → σ → Bool) (i j : σ) :
    gameteFreq h i j (false, true) = (∑ k, ind (h k j) - ∑ k, ind (h k i) * ind (h k j)) / n := by
  unfold gameteFreq; rw [← sum_sub_distrib]; congr 1
  refine sum_congr rfl fun k _ => ?_
  cases h k i <;> cases h k j <;> simp [ind]

private theorem gameteFreq_ff (h : Fin n → σ → Bool) (i j : σ) :
    gameteFreq h i j (false, false) = (n - ∑ k, ind (h k i) - ∑ k, ind (h k j) +
      ∑ k, ind (h k i) * ind (h k j)) / n := by
  have hn : (n : ℝ) = ∑ _k : Fin n, (1 : ℝ) := by simp
  unfold gameteFreq; rw [hn, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]; congr 1
  refine sum_congr rfl fun k _ => ?_
  cases h k i <;> cases h k j <;> simp [ind]

-- `r²` in terms of the allele counts `A`, `B` and the joint count `P`.
private theorem rSq_eq_counts (h : Fin n → σ → Bool) (i j : σ) :
    rSq h i j = (n * ∑ k, ind (h k i) * ind (h k j) - (∑ k, ind (h k i)) * ∑ k, ind (h k j)) ^ 2 /
      ((∑ k, ind (h k i)) * (n - ∑ k, ind (h k i)) *
        ((∑ k, ind (h k j)) * (n - ∑ k, ind (h k j)))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rSq, gameteFreq, linkageDiseq, alleleFreqFst, alleleFreqSnd]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set A := ∑ k, ind (h k i)
  set B := ∑ k, ind (h k j)
  set P := ∑ k, ind (h k i) * ind (h k j)
  have hD : linkageDiseq (gameteFreq h i j) = (n * P - A * B) / n ^ 2 := by
    rw [linkageDiseq, gameteFreq_tt, gameteFreq_tf, gameteFreq_ft, gameteFreq_ff]
    field_simp; ring
  have hden : alleleFreqFst (gameteFreq h i j) true * alleleFreqFst (gameteFreq h i j) false *
      (alleleFreqSnd (gameteFreq h i j) true * alleleFreqSnd (gameteFreq h i j) false) =
      A * (n - A) * (B * (n - B)) / (n ^ 2) ^ 2 := by
    simp only [alleleFreqFst, alleleFreqSnd, Fintype.sum_bool]
    rw [gameteFreq_tt, gameteFreq_tf, gameteFreq_ft, gameteFreq_ff]
    field_simp; ring
  rw [rSq, hD, hden, div_pow, div_div_div_cancel_right₀ (by positivity)]

private theorem sum_ind_mul_sub (a b : Fin n → ℝ) (hn : (n : ℝ) ≠ 0) :
    ∑ k, (a k - (∑ l, a l) / n) * (b k - (∑ l, b l) / n) =
      (n * ∑ k, a k * b k - (∑ k, a k) * ∑ k, b k) / n := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

/-- **`r²` is the squared sample correlation of the allele indicators.** For every sample size `n`,
`rSq h i j` equals the square of `empiricalPearson (alleleMatrix h) i j`, the sample Pearson
coefficient of rows `i` and `j` of the `0/1` allele matrix. For `n ≤ 1`, or when a site carries a
single allele, both sides are `0`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, which measures LD between two polymorphic sites by `r²` (Hill and Robertson
1968). -/
theorem rSq_eq_empiricalPearson_sq (h : Fin n → Fin S → Bool) (i j : Fin S) :
    rSq h i j = empiricalPearson (alleleMatrix h) i j ^ 2 := by
  rw [rSq_eq_counts]
  simp only [empiricalPearson, PCA.sampleCov_apply, PCA.colMean, Matrix.transpose_apply,
    alleleMatrix, Matrix.of_apply]
  change _ = ((((n : ℝ) - 1)⁻¹ * ∑ k, (ind (h k i) - (∑ l, ind (h l i)) / n) *
      (ind (h k j) - (∑ l, ind (h l j)) / n)) / (√(((n : ℝ) - 1)⁻¹ * ∑ k,
      (ind (h k i) - (∑ l, ind (h l i)) / n) * (ind (h k i) - (∑ l, ind (h l i)) / n)) *
      √(((n : ℝ) - 1)⁻¹ * ∑ k, (ind (h k j) - (∑ l, ind (h l j)) / n) *
      (ind (h k j) - (∑ l, ind (h l j)) / n)))) ^ 2
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp
    · simp only [Fin.sum_univ_one, Nat.cast_one, sub_self, inv_zero, zero_mul, zero_div,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      cases h 0 i <;> simp [ind]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hc : 0 < ((n : ℝ) - 1)⁻¹ := inv_pos.mpr (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  rw [sum_ind_mul_sub _ _ hn0, sum_ind_mul_sub _ _ hn0, sum_ind_mul_sub _ _ hn0]
  simp only [ind_mul_self]
  set A := ∑ k, ind (h k i)
  set B := ∑ k, ind (h k j)
  set P := ∑ k, ind (h k i) * ind (h k j)
  have hb (a : Fin n → Fin S → Bool) (s : Fin S) : 0 ≤ ∑ k, ind (a k s) ∧ ∑ k, ind (a k s) ≤ n := by
    refine ⟨sum_nonneg fun k _ => ?_, ?_⟩
    · cases a k s <;> simp [ind]
    · calc ∑ k, ind (a k s) ≤ ∑ _k : Fin n, (1 : ℝ) := sum_le_sum fun k _ => by
            cases a k s <;> simp [ind]
        _ = n := by simp
  have hA : 0 ≤ (n * A - A * A) / n := by
    obtain ⟨h0, h1⟩ := hb h i
    rw [show (n : ℝ) * A - A * A = A * (n - A) by ring]
    exact div_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (Nat.cast_nonneg _)
  have hB : 0 ≤ (n * B - B * B) / n := by
    obtain ⟨h0, h1⟩ := hb h j
    rw [show (n : ℝ) * B - B * B = B * (n - B) by ring]
    exact div_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (Nat.cast_nonneg _)
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hc.le hA),
    Real.sq_sqrt (mul_nonneg hc.le hB)]
  set c := ((n : ℝ) - 1)⁻¹
  have e1 : c ^ 2 * ((n * P - A * B) / n) ^ 2 = c ^ 2 * ((n * P - A * B) ^ 2 / n ^ 2) := by ring
  have e2 : c * ((n * A - A * A) / n) * (c * ((n * B - B * B) / n)) =
      c ^ 2 * (A * (n - A) * (B * (n - B)) / n ^ 2) := by ring
  rw [e1, e2, mul_div_mul_left _ _ (pow_ne_zero 2 hc.ne'),
    div_div_div_cancel_right₀ (pow_ne_zero 2 hn0)]

/-- **`r²` is the squared sample correlation of the indicator sequences.** If the sequences `a` and
`b` agree with the `0/1` indicators of allele `true` at sites `i` and `j` on the first `n` indices,
then `rSq h i j = sampleCorrSq a b n`, the moment form of the squared sample correlation of the
first `n` pairs `(a m, b m)`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, which measures LD between two polymorphic sites by `r²` (Hill and Robertson
1968). -/
theorem rSq_eq_sampleCorrSq (h : Fin n → σ → Bool) (i j : σ) {a b : ℕ → ℝ}
    (ha : ∀ k : Fin n, a k = if h k i then 1 else 0)
    (hb : ∀ k : Fin n, b k = if h k j then 1 else 0) : rSq h i j = sampleCorrSq a b n := by
  have hm (f : ℕ → ℝ) : sampleMean f n = (∑ k : Fin n, f k) / n := by
    rw [sampleMean, Fin.sum_univ_eq_sum_range]
  have ha' (k : Fin n) : a k = ind (h k i) := ha k
  have hb' (k : Fin n) : b k = ind (h k j) := hb k
  rw [rSq_eq_counts, sampleCorrSq, hm, hm, hm, hm, hm]
  simp only [ha', hb', sq, ind_mul_self]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set A := ∑ k, ind (h k i)
  set B := ∑ k, ind (h k j)
  set P := ∑ k, ind (h k i) * ind (h k j)
  have e1 : (P / n - B / n * (A / n)) * (P / n - B / n * (A / n)) =
      (n * P - A * B) * (n * P - A * B) / (n * n * (n * n)) := by field_simp
  have e2 : (B / n - B / n * (B / n)) * (A / n - A / n * (A / n)) =
      A * (n - A) * (B * (n - B)) / (n * n * (n * n)) := by field_simp
  rw [e1, e2, div_div_div_cancel_right₀ (by positivity)]

/-- **A segregating site has `r² = 1` with itself.** If some haplotype carries allele `true` and
some haplotype carries allele `false` at site `i`, then `rSq h i i = 1`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem rSq_self (h : Fin n → σ → Bool) (i : σ) {k₁ k₂ : Fin n} (h₁ : h k₁ i = true)
    (h₂ : h k₂ i = false) : rSq h i i = 1 := by
  rw [rSq_eq_counts]
  simp only [ind_mul_self]
  set A := ∑ k, ind (h k i)
  have hA : 0 < A := by
    calc (0 : ℝ) < ind (h k₁ i) := by simp [ind, h₁]
      _ ≤ A := single_le_sum (f := fun k => ind (h k i)) (fun k _ => by
            cases h k i <;> simp [ind]) (mem_univ k₁)
  have hnA : 0 < (n : ℝ) - A := by
    have : (n : ℝ) - A = ∑ k, (1 - ind (h k i)) := by simp [A, sum_sub_distrib]
    rw [this]
    calc (0 : ℝ) < 1 - ind (h k₂ i) := by simp [ind, h₂]
      _ ≤ _ := single_le_sum (f := fun k => 1 - ind (h k i)) (fun k _ => by
            cases h k i <;> simp [ind]) (mem_univ k₂)
  rw [show (n : ℝ) * A - A * A = A * (n - A) by ring, sq]
  exact div_self (mul_ne_zero (mul_ne_zero hA.ne' hnA.ne') (mul_ne_zero hA.ne' hnA.ne'))

/-- **A monomorphic site has `r² = 0` with every site.** If every haplotype carries the same allele
`b` at site `i`, then `rSq h i j = 0` for every site `j`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem rSq_eq_zero_of_forall_eq (h : Fin n → σ → Bool) {i : σ} {b : Bool}
    (hb : ∀ k, h k i = b) (j : σ) : rSq h i j = 0 := by
  rw [rSq_eq_counts]
  cases b <;> simp [ind, hb]

/-! ### The ω statistic of a window -/

/-- **Left side of a split.** The sites `i` with `i < ℓ`, that is, the first `ℓ` sites of the
window; in the source's numbering from `1` this is `L = {1, …, ℓ}`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the group of the first `l` polymorphic sites before equation (1). -/
def leftSites (S ℓ : ℕ) : Finset (Fin S) := {i | (i : ℕ) < ℓ}

/-- **Right side of a split.** The sites `i` with `ℓ ≤ i`, that is, the sites after the first `ℓ`;
in the source's numbering from `1` this is `R = {ℓ + 1, …, S}`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the group from the `(l + 1)`th to the last polymorphic site before equation
(1). -/
def rightSites (S ℓ : ℕ) : Finset (Fin S) := {i | ℓ ≤ (i : ℕ)}

/-- **Sum of pairwise LD over the pairs of a set of sites.** `pairSum r2 A` is the sum of `r2 i j`
over the pairs `i < j` of sites in `A`, each unordered pair counted once.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the sums over pairs `i, j ∈ L` and `i, j ∈ R` in equation (1). -/
noncomputable def pairSum (r2 : Fin S → Fin S → ℝ) (A : Finset (Fin S)) : ℝ :=
  ∑ i ∈ A, ∑ j ∈ A with i < j, r2 i j

/-- **Same-side LD of a split.** `withinSum r2 ℓ` adds `r2 i j` over the pairs `i < j` with both
sites on the left of split `ℓ` and over those with both sites on the right.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the numerator sums of equation (1). -/
noncomputable def withinSum (r2 : Fin S → Fin S → ℝ) (ℓ : ℕ) : ℝ :=
  pairSum r2 (leftSites S ℓ) + pairSum r2 (rightSites S ℓ)

/-- **Straddling LD of a split.** `acrossSum r2 ℓ` adds `r2 i j` over all pairs with `i` on the left
and `j` on the right of split `ℓ`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the denominator sum of equation (1). -/
noncomputable def acrossSum (r2 : Fin S → Fin S → ℝ) (ℓ : ℕ) : ℝ :=
  ∑ i ∈ leftSites S ℓ, ∑ j ∈ rightSites S ℓ, r2 i j

/-- **Kim–Nielsen ω statistic of a split.** For pairwise LD values `r2` on the `S` sites of a window
and a split `ℓ`, `omega r2 ℓ` is the mean of `r2` over the `C(ℓ, 2) + C(S − ℓ, 2)` same-side pairs
divided by its mean over the `ℓ (S − ℓ)` straddling pairs. A zero straddling sum makes the value `0`
by Lean's convention `x / 0 = 0` (`omega_eq_zero_of_acrossSum_eq_zero`). The statistic of a sample
`h` is `omega (rSq h) ℓ`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1). -/
noncomputable def omega (r2 : Fin S → Fin S → ℝ) (ℓ : ℕ) : ℝ :=
  (withinSum r2 ℓ / ((ℓ.choose 2 + (S - ℓ).choose 2 : ℕ) : ℝ)) /
    (acrossSum r2 ℓ / ((ℓ * (S - ℓ) : ℕ) : ℝ))

/-- **Maximal ω over the admissible splits.** `omegaMax r2` is the largest `omega r2 ℓ` over the
splits `ℓ ∈ {2, …, S − 2}` (`omega_le_omegaMax`, `exists_omega_eq_omegaMax`). For `S < 4` there is
no admissible split and the value is `0` (`omegaMax_eq_zero_of_lt`).

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the test statistic `ω_max` defined after equation (1). -/
noncomputable def omegaMax (r2 : Fin S → Fin S → ℝ) : ℝ :=
  ⨆ ℓ : Finset.Icc 2 (S - 2), omega r2 ℓ

/-- **The left side has ℓ sites.** For `ℓ ≤ S`, `leftSites S ℓ` has exactly `ℓ` elements.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem card_leftSites {ℓ : ℕ} (hℓ : ℓ ≤ S) : #(leftSites S ℓ) = ℓ := by
  simp [leftSites, Fin.card_filter_val_lt, hℓ]

/-- **The right side has S − ℓ sites.** `rightSites S ℓ` has exactly `S - ℓ` elements (truncated
subtraction, so `0` for `ℓ ≥ S`).

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem card_rightSites (ℓ : ℕ) : #(rightSites S ℓ) = S - ℓ := by
  have : rightSites S ℓ = (leftSites S ℓ)ᶜ := by
    ext i; simp [leftSites, rightSites]
  rw [this, card_compl, Fintype.card_fin, leftSites, Fin.card_filter_val_lt]
  omega

private theorem lt_of_mem_left_right {ℓ : ℕ} {i j : Fin S} (hi : i ∈ leftSites S ℓ)
    (hj : j ∈ rightSites S ℓ) : i < j := by
  simp only [leftSites, rightSites, mem_filter, mem_univ, true_and] at hi hj
  exact Fin.lt_def.mpr (by omega)

private theorem sum_card_lt (A : Finset (Fin S)) :
    ∑ i ∈ A, (#{j ∈ A | i < j} : ℝ) = ((#A).choose 2 : ℕ) := by
  induction A using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hms : m ∉ s := fun h => lt_irrefl _ (hm m h)
    rw [sum_insert hms, card_insert_of_notMem hms, Nat.choose_succ_succ, Nat.choose_one_right]
    have h1 : #{j ∈ insert m s | m < j} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact lt_irrefl _
      · exact not_lt.mpr (hm x hx).le
    have h2 : ∀ i ∈ s, (#{j ∈ insert m s | i < j} : ℝ) = #{j ∈ s | i < j} + 1 := by
      intro i hi
      simp only [filter_insert, hm i hi, ↓reduceIte]
      rw [card_insert_of_notMem (fun h => hms (mem_filter.mp h).1)]
      push_cast; ring
    rw [h1, sum_congr rfl h2, sum_add_distrib, ih]
    simp; ring

/-- **A constant pair sum counts pairs.** For constant LD `c`, `pairSum` over a set of `m` sites is
`C(m, 2) * c`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the normalizing binomial coefficients of equation (1). -/
theorem pairSum_const (c : ℝ) (A : Finset (Fin S)) :
    pairSum (fun _ _ => c) A = ((#A).choose 2 : ℕ) * c := by
  simp only [pairSum, sum_const, nsmul_eq_mul, ← sum_mul, sum_card_lt]

private theorem pairSum_congr {r2 r2' : Fin S → Fin S → ℝ} {A : Finset (Fin S)}
    (h : ∀ i ∈ A, ∀ j ∈ A, i < j → r2 i j = r2' i j) : pairSum r2 A = pairSum r2' A :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    h i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2

private theorem mem_leftSites {ℓ : ℕ} {i : Fin S} : i ∈ leftSites S ℓ ↔ (i : ℕ) < ℓ := by
  simp [leftSites]

private theorem mem_rightSites {ℓ : ℕ} {i : Fin S} : i ∈ rightSites S ℓ ↔ ℓ ≤ (i : ℕ) := by
  simp [rightSites]

private theorem withinSum_eq_of {r2 : Fin S → Fin S → ℝ} {ℓ : ℕ} {a : ℝ} (hℓ : ℓ ≤ S)
    (h : ∀ i j : Fin S, i < j → ((i : ℕ) < ℓ ↔ (j : ℕ) < ℓ) → r2 i j = a) :
    withinSum r2 ℓ = ((ℓ.choose 2 + (S - ℓ).choose 2 : ℕ) : ℝ) * a := by
  have hL : pairSum r2 (leftSites S ℓ) = pairSum (fun _ _ => a) (leftSites S ℓ) :=
    pairSum_congr fun i hi j hj hij => h i j hij (by
      rw [mem_leftSites] at hi hj; exact iff_of_true hi hj)
  have hR : pairSum r2 (rightSites S ℓ) = pairSum (fun _ _ => a) (rightSites S ℓ) :=
    pairSum_congr fun i hi j hj hij => h i j hij (by
      rw [mem_rightSites] at hi hj; exact iff_of_false (by omega) (by omega))
  rw [withinSum, hL, hR, pairSum_const, pairSum_const, card_leftSites hℓ, card_rightSites]
  push_cast; ring

private theorem acrossSum_eq_of {r2 : Fin S → Fin S → ℝ} {ℓ : ℕ} {b : ℝ} (hℓ : ℓ ≤ S)
    (h : ∀ i j : Fin S, (i : ℕ) < ℓ → ℓ ≤ (j : ℕ) → r2 i j = b) :
    acrossSum r2 ℓ = ((ℓ * (S - ℓ) : ℕ) : ℝ) * b := by
  rw [acrossSum, sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    h i j (mem_leftSites.mp hi) (mem_rightSites.mp hj)]
  simp only [sum_const, nsmul_eq_mul, card_leftSites hℓ, card_rightSites]
  push_cast; ring

/-- **Uniform LD gives ω = 1.** If `r2 i j = c ≠ 0` for every pair `i < j`, then `omega r2 ℓ = 1`
for every split `2 ≤ ℓ ≤ S − 2`: both means equal `c`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1). -/
theorem omega_eq_one_of_forall_eq {r2 : Fin S → Fin S → ℝ} {ℓ : ℕ} {c : ℝ} (hc : c ≠ 0)
    (h2 : 2 ≤ ℓ) (hS : ℓ + 2 ≤ S) (h : ∀ i j, i < j → r2 i j = c) : omega r2 ℓ = 1 := by
  have hw : ((ℓ.choose 2 + (S - ℓ).choose 2 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < ℓ.choose 2 := Nat.choose_pos h2
    positivity
  have ha : ((ℓ * (S - ℓ) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < ℓ * (S - ℓ) := Nat.mul_pos (by omega) (by omega)
    positivity
  rw [omega, withinSum_eq_of (by omega) fun i j hij _ => h i j hij,
    acrossSum_eq_of (by omega) fun i j hi hj => h i j (Fin.lt_def.mpr (by omega)),
    mul_div_cancel_left₀ _ hw, mul_div_cancel_left₀ _ ha, div_self hc]

/-- **No straddling LD gives the value 0.** If `acrossSum r2 ℓ = 0`, the denominator of `omega r2 ℓ`
is `0` and `omega r2 ℓ = 0`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1). -/
theorem omega_eq_zero_of_acrossSum_eq_zero {r2 : Fin S → Fin S → ℝ} {ℓ : ℕ}
    (h : acrossSum r2 ℓ = 0) : omega r2 ℓ = 0 := by
  simp [omega, h]

/-- **ω depends only on the pairs `i < j`.** If `r2 i j = r2' i j` for every pair `i < j`, then
`omega r2 ℓ = omega r2' ℓ` for every split `ℓ`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1). -/
theorem omega_congr {r2 r2' : Fin S → Fin S → ℝ} (ℓ : ℕ)
    (h : ∀ i j, i < j → r2 i j = r2' i j) : omega r2 ℓ = omega r2' ℓ := by
  have hA : acrossSum r2 ℓ = acrossSum r2' ℓ :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => h i j (lt_of_mem_left_right hi hj)
  rw [omega, omega, withinSum, withinSum, pairSum_congr fun i _ j _ hij => h i j hij,
    pairSum_congr fun i _ j _ hij => h i j hij, hA]

/-- **ω is nonnegative for nonnegative LD.** If `0 ≤ r2 i j` for every pair `i < j`, then
`0 ≤ omega r2 ℓ` for every split `ℓ`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1). -/
theorem omega_nonneg {r2 : Fin S → Fin S → ℝ} (ℓ : ℕ) (h : ∀ i j, i < j → 0 ≤ r2 i j) :
    0 ≤ omega r2 ℓ := by
  have hp (A : Finset (Fin S)) : 0 ≤ pairSum r2 A :=
    sum_nonneg fun i _ => sum_nonneg fun j hj => h i j (mem_filter.mp hj).2
  refine div_nonneg (div_nonneg (add_nonneg (hp _) (hp _)) (Nat.cast_nonneg _))
    (div_nonneg (sum_nonneg fun i hi => sum_nonneg fun j hj => h i j ?_) (Nat.cast_nonneg _))
  exact lt_of_mem_left_right hi hj

/-- **ω is unchanged by rescaling all pair values.** For `c ≠ 0`, multiplying every `r2 i j` by `c`
leaves `omega r2 ℓ` unchanged.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1). -/
theorem omega_const_mul (r2 : Fin S → Fin S → ℝ) (ℓ : ℕ) {c : ℝ} (hc : c ≠ 0) :
    omega (fun i j => c * r2 i j) ℓ = omega r2 ℓ := by
  have hw : withinSum (fun i j => c * r2 i j) ℓ = c * withinSum r2 ℓ := by
    simp only [withinSum, pairSum, mul_sum, mul_add]
  have ha : acrossSum (fun i j => c * r2 i j) ℓ = c * acrossSum r2 ℓ := by
    simp only [acrossSum, mul_sum]
  rw [omega, omega, hw, ha, mul_div_assoc c (withinSum r2 ℓ), mul_div_assoc c (acrossSum r2 ℓ),
    mul_div_mul_left _ _ hc]

/-- **More same-side LD and less straddling LD do not decrease ω.** Let `r2 ≤ r2'` on the pairs
`i < j` on one side of split `ℓ`, `r2' ≤ r2` on the straddling pairs, `r2 ≥ 0` on the same-side
pairs and `acrossSum r2' ℓ > 0`. Then `omega r2 ℓ ≤ omega r2' ℓ`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the remark after equation (1) that `ω` increases with LD within each group and
decreases with LD between groups. -/
theorem omega_le_omega {r2 r2' : Fin S → Fin S → ℝ} {ℓ : ℕ}
    (hw : ∀ i j : Fin S, i < j → ((i : ℕ) < ℓ ↔ (j : ℕ) < ℓ) → r2 i j ≤ r2' i j)
    (ha : ∀ i j : Fin S, (i : ℕ) < ℓ → ℓ ≤ (j : ℕ) → r2' i j ≤ r2 i j)
    (h0 : ∀ i j : Fin S, i < j → ((i : ℕ) < ℓ ↔ (j : ℕ) < ℓ) → 0 ≤ r2 i j)
    (hpos : 0 < acrossSum r2' ℓ) : omega r2 ℓ ≤ omega r2' ℓ := by
  have hL (i j : Fin S) (hi : i ∈ leftSites S ℓ) (hj : j ∈ leftSites S ℓ) :
      ((i : ℕ) < ℓ ↔ (j : ℕ) < ℓ) := by
    rw [mem_leftSites] at hi hj; exact iff_of_true hi hj
  have hR (i j : Fin S) (hi : i ∈ rightSites S ℓ) (hj : j ∈ rightSites S ℓ) :
      ((i : ℕ) < ℓ ↔ (j : ℕ) < ℓ) := by
    rw [mem_rightSites] at hi hj; exact iff_of_false (by omega) (by omega)
  have hW : withinSum r2 ℓ ≤ withinSum r2' ℓ :=
    add_le_add
      (sum_le_sum fun i hi => sum_le_sum fun j hj =>
        hw i j (mem_filter.mp hj).2 (hL i j hi (mem_filter.mp hj).1))
      (sum_le_sum fun i hi => sum_le_sum fun j hj =>
        hw i j (mem_filter.mp hj).2 (hR i j hi (mem_filter.mp hj).1))
  have hW0 : 0 ≤ withinSum r2 ℓ :=
    add_nonneg
      (sum_nonneg fun i hi => sum_nonneg fun j hj =>
        h0 i j (mem_filter.mp hj).2 (hL i j hi (mem_filter.mp hj).1))
      (sum_nonneg fun i hi => sum_nonneg fun j hj =>
        h0 i j (mem_filter.mp hj).2 (hR i j hi (mem_filter.mp hj).1))
  have hA : acrossSum r2' ℓ ≤ acrossSum r2 ℓ :=
    sum_le_sum fun i hi => sum_le_sum fun j hj =>
      ha i j (mem_leftSites.mp hi) (mem_rightSites.mp hj)
  set cw : ℝ := ((ℓ.choose 2 + (S - ℓ).choose 2 : ℕ) : ℝ)
  set ca : ℝ := ((ℓ * (S - ℓ) : ℕ) : ℝ)
  rcases (Nat.cast_nonneg (α := ℝ) (ℓ * (S - ℓ))).eq_or_lt with hca | hca
  · simp only [omega, ← hca, div_zero, le_refl]
  refine div_le_div₀ (div_nonneg (hW0.trans hW) (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right hW (Nat.cast_nonneg _)) (div_pos hpos hca)
    (div_le_div_of_nonneg_right hA hca.le)

/-- **Two LD blocks give a large ω.** For a split `2 ≤ ℓ ≤ S − 2`, if every same-side pair has
`r2 i j ≥ a ≥ 0`, every straddling pair has `r2 i j ≤ b` and `acrossSum r2 ℓ > 0`, then
`a / b ≤ omega r2 ℓ`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the pattern of strong LD within the two regions flanking a sweep and weak LD
across them that equation (1) is designed to detect. -/
theorem div_le_omega {r2 : Fin S → Fin S → ℝ} {ℓ : ℕ} {a b : ℝ} (h2 : 2 ≤ ℓ) (hS : ℓ + 2 ≤ S)
    (hw : ∀ i j : Fin S, i < j → ((i : ℕ) < ℓ ↔ (j : ℕ) < ℓ) → a ≤ r2 i j)
    (ha : ∀ i j : Fin S, (i : ℕ) < ℓ → ℓ ≤ (j : ℕ) → r2 i j ≤ b)
    (h0 : 0 ≤ a) (hpos : 0 < acrossSum r2 ℓ) : a / b ≤ omega r2 ℓ := by
  let r2₀ : Fin S → Fin S → ℝ := fun i j => if ((i : ℕ) < ℓ ↔ (j : ℕ) < ℓ) then a else b
  have hw₀ : ((ℓ.choose 2 + (S - ℓ).choose 2 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < ℓ.choose 2 := Nat.choose_pos h2
    positivity
  have ha₀ : ((ℓ * (S - ℓ) : ℕ) : ℝ) ≠ 0 := by
    have : 0 < ℓ * (S - ℓ) := Nat.mul_pos (by omega) (by omega)
    positivity
  have e : omega r2₀ ℓ = a / b := by
    rw [omega, withinSum_eq_of (a := a) (by omega) fun i j _ hij => ite_eq_left hij,
      acrossSum_eq_of (b := b) (by omega) fun i j hi hj => ite_eq_right (by omega),
      mul_div_cancel_left₀ _ hw₀, mul_div_cancel_left₀ _ ha₀]
  rw [← e]
  refine omega_le_omega (fun i j hij hs => ?_) (fun i j hi hj => ?_) (fun i j _ hs => ?_) hpos
  · rw [show r2₀ i j = a from ite_eq_left hs]; exact hw i j hij hs
  · rw [show r2₀ i j = b from ite_eq_right (by omega)]; exact ha i j hi hj
  · rw [show r2₀ i j = a from ite_eq_left hs]; exact h0

private theorem sum_sum_ite (A : Finset (Fin S)) (B : Fin S → Finset (Fin S))
    (f : Fin S → Fin S → ℝ) :
    ∑ i ∈ A, ∑ j ∈ B i, f i j = ∑ i, ∑ j, if i ∈ A ∧ j ∈ B i then f i j else 0 := by
  simp only [ite_and, sum_ite_irrel, sum_const_zero]
  simp

private theorem pairSum_eq_ite (r2 : Fin S → Fin S → ℝ) (A : Finset (Fin S)) :
    pairSum r2 A = ∑ i, ∑ j, if i ∈ A ∧ j ∈ A ∧ i < j then r2 i j else 0 := by
  rw [pairSum, sum_sum_ite]
  simp only [mem_filter]

private theorem acrossSum_eq_ite (r2 : Fin S → Fin S → ℝ) (ℓ : ℕ) :
    acrossSum r2 ℓ = ∑ i : Fin S, ∑ j : Fin S, if (i : ℕ) < ℓ ∧ ℓ ≤ (j : ℕ) then r2 i j else 0 := by
  rw [acrossSum, sum_sum_ite]
  simp only [mem_leftSites, mem_rightSites]

/-- **Same-side and straddling pairs partition all pairs.** For every split `ℓ`,
`withinSum r2 ℓ + acrossSum r2 ℓ` is the sum of `r2 i j` over all pairs `i < j` of the window.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1). -/
theorem withinSum_add_acrossSum (r2 : Fin S → Fin S → ℝ) (ℓ : ℕ) :
    withinSum r2 ℓ + acrossSum r2 ℓ = pairSum r2 univ := by
  rw [withinSum, pairSum_eq_ite, pairSum_eq_ite, pairSum_eq_ite, acrossSum_eq_ite,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mem_leftSites, mem_rightSites, mem_univ, true_and, Fin.lt_def]
  split_ifs <;> first | (exfalso; omega) | simp

private theorem sum_sum_rev (F : Fin S → Fin S → ℝ) :
    ∑ i, ∑ j, F i j = ∑ a, ∑ b, F (Fin.rev b) (Fin.rev a) := by
  rw [sum_comm]
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun j => Fintype.sum_equiv Fin.revPerm _ _
    (fun i => by simp))

private theorem sum_rev_ite (r2 : Fin S → Fin S → ℝ) (P Q : Fin S → Fin S → Prop)
    [DecidableRel P] [DecidableRel Q] (hPQ : ∀ a b, P (Fin.rev b) (Fin.rev a) ↔ Q a b) :
    ∑ i, ∑ j, (if P i j then r2 (Fin.rev j) (Fin.rev i) else 0) =
      ∑ a, ∑ b, if Q a b then r2 a b else 0 := by
  rw [sum_sum_rev]
  simp only [Fin.rev_rev]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => if_congr (hPQ a b) rfl rfl

/-- **Reversing the window reflects the split.** For `ℓ ≤ S`, reading the window in the opposite
order, which sends the pair value of sites `i < j` to `r2 (Fin.rev j) (Fin.rev i)`, turns split `ℓ`
into split `S − ℓ`: the two sides are exchanged.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1). -/
theorem omega_reverse (r2 : Fin S → Fin S → ℝ) {ℓ : ℕ} (hℓ : ℓ ≤ S) :
    omega (fun i j => r2 (Fin.rev j) (Fin.rev i)) ℓ = omega r2 (S - ℓ) := by
  have hL : pairSum (fun i j => r2 (Fin.rev j) (Fin.rev i)) (leftSites S ℓ) =
      pairSum r2 (rightSites S (S - ℓ)) := by
    rw [pairSum_eq_ite, pairSum_eq_ite]
    exact sum_rev_ite r2 _ _ fun a b => by
      simp only [mem_leftSites, mem_rightSites, Fin.lt_def, Fin.val_rev]; omega
  have hR : pairSum (fun i j => r2 (Fin.rev j) (Fin.rev i)) (rightSites S ℓ) =
      pairSum r2 (leftSites S (S - ℓ)) := by
    rw [pairSum_eq_ite, pairSum_eq_ite]
    exact sum_rev_ite r2 _ _ fun a b => by
      simp only [mem_leftSites, mem_rightSites, Fin.lt_def, Fin.val_rev]; omega
  have hA : acrossSum (fun i j => r2 (Fin.rev j) (Fin.rev i)) ℓ = acrossSum r2 (S - ℓ) := by
    rw [acrossSum_eq_ite, acrossSum_eq_ite]
    exact sum_rev_ite r2 _ _ fun a b => by simp only [Fin.val_rev]; omega
  have e : S - (S - ℓ) = ℓ := by omega
  rw [omega, omega, withinSum, withinSum, hL, hR, hA, e, add_comm (pairSum r2 _),
    add_comm (ℓ.choose 2), mul_comm ℓ]

/-- **ω_max bounds ω at every admissible split.** For `ℓ ∈ {2, …, S − 2}`,
`omega r2 ℓ ≤ omegaMax r2`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the definition of `ω_max` after equation (1). -/
theorem omega_le_omegaMax (r2 : Fin S → Fin S → ℝ) {ℓ : ℕ} (hℓ : ℓ ∈ Icc 2 (S - 2)) :
    omega r2 ℓ ≤ omegaMax r2 :=
  le_ciSup (f := fun ℓ : Icc 2 (S - 2) => omega r2 ℓ) (Set.finite_range _).bddAbove ⟨ℓ, hℓ⟩

/-- **ω_max is attained at a split.** For `S ≥ 4` some split `ℓ ∈ {2, …, S − 2}` has
`omega r2 ℓ = omegaMax r2`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the definition of `ω_max` after equation (1). -/
theorem exists_omega_eq_omegaMax (r2 : Fin S → Fin S → ℝ) (hS : 4 ≤ S) :
    ∃ ℓ ∈ Icc 2 (S - 2), omega r2 ℓ = omegaMax r2 := by
  have : Nonempty (Icc 2 (S - 2)) := ⟨⟨2, mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
  obtain ⟨⟨ℓ, hℓ⟩, he⟩ := exists_eq_ciSup_of_finite (f := fun ℓ : Icc 2 (S - 2) => omega r2 ℓ)
  exact ⟨ℓ, hℓ, he⟩

/-- **Windows with fewer than four sites have ω_max = 0.** For `S < 4` there is no split
`ℓ ∈ {2, …, S − 2}`, and `omegaMax r2` is the supremum of the empty family of reals, `0`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, the range `l = 2, …, S − 2` before equation (1). -/
theorem omegaMax_eq_zero_of_lt (r2 : Fin S → Fin S → ℝ) (hS : S < 4) : omegaMax r2 = 0 := by
  have : IsEmpty (Icc 2 (S - 2)) := ⟨fun ℓ => by have := mem_Icc.mp ℓ.2; omega⟩
  exact Real.iSup_of_isEmpty _

/-- **ω_max does not depend on the direction of the window.** Reading the sites in the opposite
order leaves `omegaMax` unchanged.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1) and the definition of `ω_max`. -/
theorem omegaMax_reverse (r2 : Fin S → Fin S → ℝ) :
    omegaMax (fun i j => r2 (Fin.rev j) (Fin.rev i)) = omegaMax r2 := by
  have hmem (ℓ : ℕ) (h : ℓ ∈ Icc 2 (S - 2)) : S - ℓ ∈ Icc 2 (S - 2) := by
    rw [mem_Icc] at h ⊢; omega
  let e : Icc 2 (S - 2) ≃ Icc 2 (S - 2) :=
    Function.Involutive.toPerm (fun ℓ => ⟨S - ℓ, hmem ℓ ℓ.2⟩) fun ℓ => by
      have := mem_Icc.mp ℓ.2
      ext; simp only; omega
  unfold omegaMax
  conv_rhs => rw [← e.iSup_comp]
  refine iSup_congr fun ℓ => ?_
  have := mem_Icc.mp ℓ.2
  rw [omega_reverse r2 (by omega)]
  rfl

/-! ### The ω statistic of a sample -/

/-- **`r²` of the reversed sample.** Reading the sites of a sample in the opposite order gives the
pair values `rSq h (Fin.rev j) (Fin.rev i)` at `i, j`.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*. -/
theorem rSq_reverse (h : Fin n → Fin S → Bool) (i j : Fin S) :
    rSq (fun k s => h k (Fin.rev s)) i j = rSq h (Fin.rev j) (Fin.rev i) :=
  rSq_comm h (Fin.rev j) (Fin.rev i)

/-- **The ω_max of a sample does not depend on the direction of the window.** Reversing the order of
the sites of a sample leaves `omegaMax (rSq h)` unchanged.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1) and the definition of `ω_max`. -/
theorem omegaMax_rSq_reverse (h : Fin n → Fin S → Bool) :
    omegaMax (rSq fun k s => h k (Fin.rev s)) = omegaMax (rSq h) := by
  have : rSq (fun k s => h k (Fin.rev s)) = fun i j => rSq h (Fin.rev j) (Fin.rev i) :=
    funext fun i => funext fun j => rSq_reverse h i j
  rw [this, omegaMax_reverse]

/-- **ω of a sample is nonnegative.** `0 ≤ omega (rSq h) ℓ` for every sample and split.

Source: Y. Kim and R. Nielsen, *Linkage disequilibrium as a signature of selective sweeps*, Genetics
167 (2004), 1513–1524, doi:10.1534/genetics.103.025387, section *Patterns of LD revealed by simple
summary statistics*, equation (1). -/
theorem omega_rSq_nonneg (h : Fin n → Fin S → Bool) (ℓ : ℕ) : 0 ≤ omega (rSq h) ℓ :=
  omega_nonneg ℓ fun i j _ => rSq_nonneg h i j

end Domains.Biology.PopulationGenetics.KimNielsenOmega
