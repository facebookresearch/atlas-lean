/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.ConstrainedOptimization
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.Distributions.Binomial

/-!
# Variant composition of pooled viral samples

A pooled sample, such as wastewater, mixes `v` viral variants with unknown proportions `w` in the
simplex `S = {w : Fin v → ℝ | (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1}`, so each `w j ≤ 1`
(Valieris, Drummond, Defelicibus, Dias-Neto, Rosales and Silva 2021). At each of `s` marker
polymorphisms (sites) `i` the reads give `ca i` alternate-allele and `cr i` reference-allele
counts, and the signature matrix `P` records the probability `P i j ∈ [0, 1]` that a read from
variant `j` carries the alternate allele at site `i`. Reads are drawn independently: a read at
site `i` comes from variant `j` with probability `w j` and then carries the alternate allele with
probability `P i j`. Given the coverage `ca i + cr i`, the latent counts of the alternate and
reference reads from each variant follow the multinomial law with cell probabilities
`P i j * w j` and `(1 - P i j) * w j`, and the alternate-allele probability of a read at site `i`
is the mixture `(P *ᵥ w) i = ∑ j, P i j * w j`.

## Main definitions

* `likelihood P ca cr w`: the source's likelihood `L(w)`, the product over sites of the sums of the
  multinomial weights of the latent assignments compatible with the observed counts. For `P` with
  entries in `[0, 1]` and `w ∈ S`, these weights are the multinomial probabilities of the
  assignments.
* `logLikelihood P ca cr w`: the log-likelihood
  `ℓ(w) = ∑ i, (ca i * log ((P *ᵥ w) i) + cr i * log (1 - (P *ᵥ w) i))` of the source's Lemma 1.
* `effectiveDomain P ca cr`: the `w ∈ S` with `(P *ᵥ w) i > 0` at every site with `ca i > 0` and
  `(P *ᵥ w) i < 1` at every site with `cr i > 0`. When the entries of `P` lie in `[0, 1]`, these
  are the points of `S` at which the counts have positive likelihood.

## Main results

* `likelihood_eq_prod`: on the hyperplane `∑ j, w j = 1`, summing the multinomial weights of the
  latent assignments gives
  `L(w) = ∏ i, choose (ca i + cr i) (ca i) * (P *ᵥ w) i ^ ca i * (1 - (P *ᵥ w) i) ^ cr i`.
* `concaveOn_logLikelihood_and_mle`: **the statement of the page.** For a signature matrix with
  entries in `[0, 1]`: on `S` the likelihood is that of independent binomial counts with success
  probabilities `(P *ᵥ w) i`; it vanishes on `S` outside the effective domain `D`, and on `D` it is
  positive and its logarithm is `ℓ` plus a constant (Lemma 1); `ℓ` is concave on the convex set
  `D`, the likelihood is log-concave on all of `S`, and `D = S` when every entry of `P` lies in
  `(0, 1)` (Lemma 2); local maximizers of the likelihood on `S`, and of `ℓ` on `D`, are global;
  for `v > 0` maximum-likelihood compositions exist, and when `D` is nonempty they are the
  maximizers of the concave `ℓ` over `D`; when `D` is nonempty and `ℓ` is strictly concave on `D`
  the maximizer is unique; and `ℓ` is strictly concave on `D` when the rows of `P` at the sites
  with reads have full column rank.

## Implementation notes

`Real.log 0 = 0` in Lean, so `ℓ` is a real number everywhere, while the log-likelihood is `-∞` at
the points of `S` where some site has `ca i > 0` and `(P *ᵥ w) i = 0`, or `cr i > 0` and
`(P *ᵥ w) i = 1`: the likelihood vanishes there. Such points exist as soon as some `P i j = 0` at
a site with `ca i > 0`, or some `P i j = 1` at a site with `cr i > 0`: the vertex `j` of `S` is
one. There the junk values of `ℓ` can break its concavity on `S` (the tests give an example).
The concavity is therefore stated on the effective domain `D`, where the source's computation of
the Hessian applies, and, for `P` with entries in `[0, 1]`, on all of `S` as log-concavity of the
likelihood, which is what the concavity of the log-likelihood on `S` means once `log 0 = -∞`. With
every `P i j ∈ (0, 1)`, `D = S`.

The source's likelihood maximization is the convex program of maximizing the concave `ℓ` over
`S`; here the maximum-likelihood compositions are the maximizers of `L` on the compact set `S`,
which exist when `v > 0` and, for `P` with entries in `[0, 1]` and `D` nonempty, are the maximizers
of `ℓ` on `D`. For `P` with entries in `[0, 1]` and `D` empty, the likelihood vanishes on all of
`S`, so every composition maximizes it; when `v ≥ 2` the maximizer is then not unique, even if `P`
has full column rank (the tests give an example). Uniqueness is stated for a nonempty `D`. Strict
concavity on `D` needs only the rows of `P` at the sites with reads, `ca i + cr i > 0`, to have
full column rank.

The simplex is ATLAS's `MathlibExt.Analysis.Convex.ConstrainedOptimization.simplex`, with its
convexity and compactness, as Mathlib's `stdSimplex` is deprecated; the binomial law is Mathlib's
`ProbabilityTheory.binomial`, the multinomial theorem is Mathlib's
`Finset.sum_pow_eq_sum_piAntidiag`, and the passage from local to global maximizers and the
uniqueness of maximizers are Mathlib's `IsMaxOn.of_isLocalMaxOn_of_concaveOn` and
`StrictConcaveOn.eq_of_isMaxOn`.

## References

* R. Valieris, R. Drummond, A. Defelicibus, E. Dias-Neto, R. A. Rosales and I. T. Silva,
  *A mixture model for determining SARS-Cov-2 variant composition in pooled samples*,
  arXiv:2110.01117 (2021), Section 2 (the model and Lemma 1), Section 3.4 (Lemma 2) and the
  Appendix (their proofs).
-/

@[expose] public section

open Finset Matrix Real Set Filter Topology
open MathlibExt.Analysis.Convex.ConstrainedOptimization

namespace Domains.Biology.Omics.PooledVariantComposition

variable {s v : ℕ}

/-- **Likelihood of variant proportions in pooled viral sequencing** (Valieris et al. 2021,
Section 2). For an `s × v` signature matrix `P`, alternate and reference read counts `ca i` and
`cr i` at each site `i` and proportions `w`,
`L(w) = ∏ i, ∑ za, ∑ zr, M(za, zr) * ∏ j, (P i j * w j) ^ za j * ((1 - P i j) * w j) ^ zr j`,
where `za` and `zr : Fin v → ℕ` run over the latent counts of the alternate and reference reads
from each variant with `∑ j, za j = ca i` and `∑ j, zr j = cr i`, and
`M(za, zr) = (ca i + cr i)! / ((∏ j, (za j)!) * ∏ j, (zr j)!)` is the multinomial coefficient of
the `2 * v` cells (`Nat.multinomial` over `Fin v ⊕ Fin v`). -/
noncomputable def likelihood (P : Matrix (Fin s) (Fin v) ℝ) (ca cr : Fin s → ℕ) (w : Fin v → ℝ) :
    ℝ :=
  ∏ i, ∑ za ∈ univ.piAntidiag (ca i), ∑ zr ∈ univ.piAntidiag (cr i),
    (Nat.multinomial univ (Sum.elim za zr) : ℝ) *
      ∏ j, (P i j * w j) ^ za j * ((1 - P i j) * w j) ^ zr j

/-- **Log-likelihood of variant proportions in pooled viral sequencing** (Valieris et al. 2021,
Lemma 1). For an `s × v` signature matrix `P`, alternate and reference read counts `ca i` and
`cr i` at each site `i` and proportions `w`,
`ℓ(w) = ∑ i, (ca i * log ((P *ᵥ w) i) + cr i * log (1 - (P *ᵥ w) i))`, where
`(P *ᵥ w) i = ∑ j, P i j * w j` and `log` is `Real.log`, with `log 0 = 0` and
`log x = log |x|`. -/
noncomputable def logLikelihood (P : Matrix (Fin s) (Fin v) ℝ) (ca cr : Fin s → ℕ)
    (w : Fin v → ℝ) : ℝ :=
  ∑ i, ((ca i : ℝ) * log ((P *ᵥ w) i) + (cr i : ℝ) * log (1 - (P *ᵥ w) i))

-- The effective domain: the proportions in the simplex at which every logarithm of `ℓ` that a
-- positive count multiplies has a positive argument, the alternate-allele probability being
-- positive at every site with alternate reads and below one at every site with reference reads.
def effectiveDomain (P : Matrix (Fin s) (Fin v) ℝ) (ca cr : Fin s → ℕ) : Set (Fin v → ℝ) :=
  {w | w ∈ simplex v ∧ ∀ i, (0 < ca i → 0 < (P *ᵥ w) i) ∧ (0 < cr i → (P *ᵥ w) i < 1)}

/-! ### The likelihood in closed form -/

-- The multinomial coefficient of the `2 * v` cells splits into the binomial coefficient of the
-- alternate and reference totals and the multinomial coefficients of each (the `Finset` form of
-- Mathlib's `Multiset.multinomial_add`).
private lemma multinomial_sumElim (za zr : Fin v → ℕ) :
    Nat.multinomial univ (Sum.elim za zr) =
      (∑ j, za j + ∑ j, zr j).choose (∑ j, za j) * Nat.multinomial univ za *
        Nat.multinomial univ zr := by
  have h1 := Nat.multinomial_spec (univ : Finset (Fin v ⊕ Fin v)) (Sum.elim za zr)
  have h2 := Nat.multinomial_spec (univ : Finset (Fin v)) za
  have h3 := Nat.multinomial_spec (univ : Finset (Fin v)) zr
  have h4 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (∑ j, za j) (∑ j, zr j))
  rw [Nat.add_sub_cancel_left] at h4
  simp only [Fintype.prod_sum_type, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h1
  have hpos : 0 < (∏ j, (za j).factorial) * ∏ j, (zr j).factorial :=
    Nat.mul_pos (Finset.prod_pos fun j _ => Nat.factorial_pos _)
      (Finset.prod_pos fun j _ => Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [h1, ← h4, ← h2, ← h3]
  ring

-- On the hyperplane `∑ j, w j = 1`, the reference-allele mixture is `1 - (P *ᵥ w) i`.
private lemma sum_one_sub_mul (P : Matrix (Fin s) (Fin v) ℝ) {w : Fin v → ℝ}
    (hw : ∑ j, w j = 1) (i : Fin s) : ∑ j, (1 - P i j) * w j = 1 - (P *ᵥ w) i := by
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hw]
  rfl

-- Summing the multinomial weights of the latent assignments (the source's proof of Lemma 1): on
-- the hyperplane `∑ j, w j = 1`, the likelihood is the product over the sites of
-- `choose (ca i + cr i) (ca i) * p ^ ca i * (1 - p) ^ cr i` with `p = (P *ᵥ w) i`.
theorem likelihood_eq_prod (P : Matrix (Fin s) (Fin v) ℝ) (ca cr : Fin s → ℕ) {w : Fin v → ℝ}
    (hw : ∑ j, w j = 1) :
    likelihood P ca cr w =
      ∏ i, ((ca i + cr i).choose (ca i) : ℝ) * (P *ᵥ w) i ^ ca i * (1 - (P *ᵥ w) i) ^ cr i := by
  unfold likelihood
  refine Finset.prod_congr rfl fun i _ => ?_
  set A : (Fin v → ℕ) → ℝ := fun za => (Nat.multinomial univ za : ℝ) * ∏ j, (P i j * w j) ^ za j
  set B : (Fin v → ℕ) → ℝ := fun zr =>
    (Nat.multinomial univ zr : ℝ) * ∏ j, ((1 - P i j) * w j) ^ zr j
  have key : ∀ za ∈ univ.piAntidiag (ca i), ∀ zr ∈ univ.piAntidiag (cr i),
      (Nat.multinomial univ (Sum.elim za zr) : ℝ) *
          ∏ j, (P i j * w j) ^ za j * ((1 - P i j) * w j) ^ zr j =
        ((ca i + cr i).choose (ca i) : ℝ) * (A za * B zr) := by
    intro za hza zr hzr
    rw [Finset.mem_piAntidiag] at hza hzr
    rw [multinomial_sumElim, Finset.prod_mul_distrib]
    simp only [A, B, hza.1, hzr.1]
    push_cast
    ring
  calc ∑ za ∈ univ.piAntidiag (ca i), ∑ zr ∈ univ.piAntidiag (cr i),
          (Nat.multinomial univ (Sum.elim za zr) : ℝ) *
            ∏ j, (P i j * w j) ^ za j * ((1 - P i j) * w j) ^ zr j
      = ∑ za ∈ univ.piAntidiag (ca i), ∑ zr ∈ univ.piAntidiag (cr i),
          ((ca i + cr i).choose (ca i) : ℝ) * (A za * B zr) :=
        Finset.sum_congr rfl fun za hza => Finset.sum_congr rfl fun zr hzr => key za hza zr hzr
    _ = ((ca i + cr i).choose (ca i) : ℝ) *
          ((∑ za ∈ univ.piAntidiag (ca i), A za) * ∑ zr ∈ univ.piAntidiag (cr i), B zr) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ = ((ca i + cr i).choose (ca i) : ℝ) *
          ((∑ j, P i j * w j) ^ ca i * (∑ j, (1 - P i j) * w j) ^ cr i) := by
        rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_pow_eq_sum_piAntidiag]
    _ = _ := by
        rw [sum_one_sub_mul P hw i]
        simp only [mulVec, dotProduct]
        ring

/-! ### The likelihood on the simplex -/

-- For a signature matrix with entries in `[0, 1]`, every alternate-allele mixture at a point of
-- the simplex lies in `[0, 1]`.
private lemma mulVec_mem_Icc {P : Matrix (Fin s) (Fin v) ℝ} (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1)
    {w : Fin v → ℝ} (hw : w ∈ simplex v) (i : Fin s) : (P *ᵥ w) i ∈ Icc (0 : ℝ) 1 := by
  have h : (P *ᵥ w) i = ∑ j, P i j * w j := rfl
  rw [h]
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hP i j).1 (hw.1 j), ?_⟩
  calc ∑ j, P i j * w j ≤ ∑ j, w j :=
        Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (hw.1 j) (hP i j).2
    _ = 1 := hw.2

-- For a signature matrix with entries in `[0, 1]`, the likelihood is nonnegative on the simplex.
lemma likelihood_nonneg {P : Matrix (Fin s) (Fin v) ℝ} (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1)
    (ca cr : Fin s → ℕ) {w : Fin v → ℝ} (hw : w ∈ simplex v) : 0 ≤ likelihood P ca cr w := by
  rw [likelihood_eq_prod P ca cr hw.2]
  refine Finset.prod_nonneg fun i _ => ?_
  have h := mulVec_mem_Icc hP hw i
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.1 _))
    (pow_nonneg (sub_nonneg.2 h.2) _)

-- Each factor of the closed form is positive on the effective domain.
private lemma factor_pos {P : Matrix (Fin s) (Fin v) ℝ} {ca cr : Fin s → ℕ} {w : Fin v → ℝ}
    (hw : w ∈ effectiveDomain P ca cr) (i : Fin s) :
    0 < ((ca i + cr i).choose (ca i) : ℝ) * (P *ᵥ w) i ^ ca i * (1 - (P *ᵥ w) i) ^ cr i := by
  have hc : (0 : ℝ) < (ca i + cr i).choose (ca i) :=
    Nat.cast_pos.2 (Nat.choose_pos (Nat.le_add_right _ _))
  have ha : 0 < (P *ᵥ w) i ^ ca i := by
    rcases Nat.eq_zero_or_pos (ca i) with h | h
    · simp [h]
    · exact pow_pos ((hw.2 i).1 h) _
  have hr : 0 < (1 - (P *ᵥ w) i) ^ cr i := by
    rcases Nat.eq_zero_or_pos (cr i) with h | h
    · simp [h]
    · exact pow_pos (sub_pos.2 ((hw.2 i).2 h)) _
  exact mul_pos (mul_pos hc ha) hr

-- The likelihood is positive on the effective domain.
lemma likelihood_pos {P : Matrix (Fin s) (Fin v) ℝ} {ca cr : Fin s → ℕ} {w : Fin v → ℝ}
    (hw : w ∈ effectiveDomain P ca cr) : 0 < likelihood P ca cr w := by
  rw [likelihood_eq_prod P ca cr hw.1.2]
  exact Finset.prod_pos fun i _ => factor_pos hw i

-- For a signature matrix with entries in `[0, 1]`, the likelihood vanishes on the simplex outside
-- the effective domain.
lemma likelihood_eq_zero {P : Matrix (Fin s) (Fin v) ℝ} (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1)
    {ca cr : Fin s → ℕ} {w : Fin v → ℝ} (hw : w ∈ simplex v)
    (hwD : w ∉ effectiveDomain P ca cr) : likelihood P ca cr w = 0 := by
  rw [likelihood_eq_prod P ca cr hw.2]
  have : ¬ ∀ i, (0 < ca i → 0 < (P *ᵥ w) i) ∧ (0 < cr i → (P *ᵥ w) i < 1) :=
    fun h => hwD ⟨hw, h⟩
  push Not at this
  obtain ⟨i, hi⟩ := this
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have h := mulVec_mem_Icc hP hw i
  by_cases ha : 0 < ca i ∧ (P *ᵥ w) i ≤ 0
  · rw [le_antisymm ha.2 h.1, zero_pow ha.1.ne']
    ring
  · have hr := hi (fun h0 => by
      by_contra hneg
      exact ha ⟨h0, not_lt.1 hneg⟩)
    rw [le_antisymm h.2 hr.2, sub_self, zero_pow hr.1.ne']
    ring

-- Lemma 1: on the effective domain, the log-likelihood is `ℓ` up to an additive constant.
theorem log_likelihood {P : Matrix (Fin s) (Fin v) ℝ} {ca cr : Fin s → ℕ} {w : Fin v → ℝ}
    (hw : w ∈ effectiveDomain P ca cr) :
    log (likelihood P ca cr w) =
      logLikelihood P ca cr w + ∑ i, log ((ca i + cr i).choose (ca i)) := by
  rw [likelihood_eq_prod P ca cr hw.1.2, Real.log_prod fun i _ => (factor_pos hw i).ne',
    logLikelihood, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := factor_pos hw i
  have hc : (0 : ℝ) < (ca i + cr i).choose (ca i) :=
    Nat.cast_pos.2 (Nat.choose_pos (Nat.le_add_right _ _))
  have hca : (P *ᵥ w) i ^ ca i ≠ 0 := by
    rcases Nat.eq_zero_or_pos (ca i) with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ ((hw.2 i).1 h0).ne'
  have hcr : (1 - (P *ᵥ w) i) ^ cr i ≠ 0 := by
    rcases Nat.eq_zero_or_pos (cr i) with h0 | h0
    · simp [h0]
    · exact pow_ne_zero _ (sub_pos.2 ((hw.2 i).2 h0)).ne'
  rw [Real.log_mul (mul_ne_zero hc.ne' hca) hcr, Real.log_mul hc.ne' hca, Real.log_pow,
    Real.log_pow]
  ring

/-! ### Concavity -/

-- `c * log` is concave along a segment whose ends are positive when `c > 0`.
private lemma mul_log_combo_le {c a b x y : ℝ} (hc : 0 ≤ c) (hxy : 0 < c → 0 < x ∧ 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (c * log x) + b * (c * log y) ≤ c * log (a * x + b * y) := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  obtain ⟨hx, hy⟩ := hxy hc
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) ha hb hab
  simp only [smul_eq_mul] at h
  calc a * (c * log x) + b * (c * log y) = c * (a * log x + b * log y) := by ring
    _ ≤ c * log (a * x + b * y) := mul_le_mul_of_nonneg_left h hc.le

-- `c * log` is strictly concave along a segment with distinct positive ends when `c > 0`.
private lemma mul_log_combo_lt {c a b x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * (c * log x) + b * (c * log y) < c * log (a * x + b * y) := by
  have h := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) hxy ha hb hab
  simp only [smul_eq_mul] at h
  calc a * (c * log x) + b * (c * log y) = c * (a * log x + b * log y) := by ring
    _ < c * log (a * x + b * y) := mul_lt_mul_of_pos_left h hc

-- The alternate-allele mixture is linear in the proportions.
private lemma mulVec_combo (P : Matrix (Fin s) (Fin v) ℝ) (x y : Fin v → ℝ) (a b : ℝ)
    (i : Fin s) : (P *ᵥ (a • x + b • y)) i = a * (P *ᵥ x) i + b * (P *ᵥ y) i := by
  simp [mulVec_add, mulVec_smul]

-- The effective domain is convex.
theorem convex_effectiveDomain (P : Matrix (Fin s) (Fin v) ℝ) (ca cr : Fin s → ℕ) :
    Convex ℝ (effectiveDomain P ca cr) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_simplex v hx.1 hy.1 ha hb hab, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [mulVec_combo]
    simpa only [smul_eq_mul, Set.mem_Ioi] using
      (convex_Ioi (0 : ℝ)) ((hx.2 i).1 h) ((hy.2 i).1 h) ha hb hab
  · rw [mulVec_combo]
    simpa only [smul_eq_mul, Set.mem_Iio] using
      (convex_Iio (1 : ℝ)) ((hx.2 i).2 h) ((hy.2 i).2 h) ha hb hab

-- The terms of `ℓ` at one site, along a segment of the effective domain.
private lemma site_le {P : Matrix (Fin s) (Fin v) ℝ} {ca cr : Fin s → ℕ} {x y : Fin v → ℝ}
    (hx : x ∈ effectiveDomain P ca cr) (hy : y ∈ effectiveDomain P ca cr) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin s) :
    a * ((ca i : ℝ) * log ((P *ᵥ x) i) + (cr i : ℝ) * log (1 - (P *ᵥ x) i)) +
        b * ((ca i : ℝ) * log ((P *ᵥ y) i) + (cr i : ℝ) * log (1 - (P *ᵥ y) i)) ≤
      (ca i : ℝ) * log ((P *ᵥ (a • x + b • y)) i) +
        (cr i : ℝ) * log (1 - (P *ᵥ (a • x + b • y)) i) := by
  have hq : 1 - (P *ᵥ (a • x + b • y)) i = a * (1 - (P *ᵥ x) i) + b * (1 - (P *ᵥ y) i) := by
    rw [mulVec_combo]
    linear_combination -hab
  rw [hq, mulVec_combo]
  have h1 := mul_log_combo_le (Nat.cast_nonneg (ca i))
    (fun h => ⟨(hx.2 i).1 (Nat.cast_pos.1 h), (hy.2 i).1 (Nat.cast_pos.1 h)⟩) ha hb hab
  have h2 := mul_log_combo_le (Nat.cast_nonneg (cr i))
    (fun h => ⟨sub_pos.2 ((hx.2 i).2 (Nat.cast_pos.1 h)),
      sub_pos.2 ((hy.2 i).2 (Nat.cast_pos.1 h))⟩) ha hb hab
  calc _ = (a * ((ca i : ℝ) * log ((P *ᵥ x) i)) + b * ((ca i : ℝ) * log ((P *ᵥ y) i))) +
        (a * ((cr i : ℝ) * log (1 - (P *ᵥ x) i)) +
          b * ((cr i : ℝ) * log (1 - (P *ᵥ y) i))) := by ring
    _ ≤ _ := add_le_add h1 h2

-- Lemma 2: `ℓ` is concave on the effective domain.
theorem concaveOn_logLikelihood (P : Matrix (Fin s) (Fin v) ℝ) (ca cr : Fin s → ℕ) :
    ConcaveOn ℝ (effectiveDomain P ca cr) (logLikelihood P ca cr) := by
  refine ⟨convex_effectiveDomain P ca cr, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [logLikelihood, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => site_le hx hy ha hb hab i

-- If the rows of `P` at the sites with reads have full column rank, `ℓ` is strictly concave on
-- the effective domain.
theorem strictConcaveOn_logLikelihood (P : Matrix (Fin s) (Fin v) ℝ) (ca cr : Fin s → ℕ)
    (hrank : ∀ u : Fin v → ℝ, (∀ i, 0 < ca i + cr i → (P *ᵥ u) i = 0) → u = 0) :
    StrictConcaveOn ℝ (effectiveDomain P ca cr) (logLikelihood P ca cr) := by
  refine ⟨convex_effectiveDomain P ca cr, fun x hx y hy hxy a b ha hb hab => ?_⟩
  obtain ⟨i₀, hi₀, hne⟩ : ∃ i, 0 < ca i + cr i ∧ (P *ᵥ x) i ≠ (P *ᵥ y) i := by
    by_contra h
    push Not at h
    exact hxy (sub_eq_zero.1 (hrank (x - y) fun i hi => by
      rw [mulVec_sub, Pi.sub_apply, h i hi, sub_self]))
  simp only [logLikelihood, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ => site_le hx hy ha.le hb.le hab i)
    ⟨i₀, Finset.mem_univ _, ?_⟩
  have hq : 1 - (P *ᵥ (a • x + b • y)) i₀ =
      a * (1 - (P *ᵥ x) i₀) + b * (1 - (P *ᵥ y) i₀) := by
    rw [mulVec_combo]
    linear_combination -hab
  rw [hq, mulVec_combo]
  have h1 := mul_log_combo_le (Nat.cast_nonneg (ca i₀))
    (fun h => ⟨(hx.2 i₀).1 (Nat.cast_pos.1 h), (hy.2 i₀).1 (Nat.cast_pos.1 h)⟩) ha.le hb.le hab
  have h2 := mul_log_combo_le (Nat.cast_nonneg (cr i₀))
    (fun h => ⟨sub_pos.2 ((hx.2 i₀).2 (Nat.cast_pos.1 h)),
      sub_pos.2 ((hy.2 i₀).2 (Nat.cast_pos.1 h))⟩) ha.le hb.le hab
  have hsplit :
      a * ((ca i₀ : ℝ) * log ((P *ᵥ x) i₀) + (cr i₀ : ℝ) * log (1 - (P *ᵥ x) i₀)) +
          b * ((ca i₀ : ℝ) * log ((P *ᵥ y) i₀) + (cr i₀ : ℝ) * log (1 - (P *ᵥ y) i₀)) =
        (a * ((ca i₀ : ℝ) * log ((P *ᵥ x) i₀)) + b * ((ca i₀ : ℝ) * log ((P *ᵥ y) i₀))) +
          (a * ((cr i₀ : ℝ) * log (1 - (P *ᵥ x) i₀)) +
            b * ((cr i₀ : ℝ) * log (1 - (P *ᵥ y) i₀))) := by ring
  rw [hsplit]
  rcases Nat.eq_zero_or_pos (ca i₀) with h0 | h0
  · have hcr : 0 < cr i₀ := by omega
    have h2' := mul_log_combo_lt (Nat.cast_pos.2 hcr) (sub_pos.2 ((hx.2 i₀).2 hcr))
      (sub_pos.2 ((hy.2 i₀).2 hcr)) (fun h => hne (by linarith)) ha hb hab
    exact add_lt_add_of_le_of_lt h1 h2'
  · have h1' := mul_log_combo_lt (Nat.cast_pos.2 h0) ((hx.2 i₀).1 h0) ((hy.2 i₀).1 h0) hne ha hb
      hab
    exact add_lt_add_of_lt_of_le h1' h2

-- With every entry of `P` in `(0, 1)`, the effective domain is the whole simplex.
theorem effectiveDomain_eq_simplex {P : Matrix (Fin s) (Fin v) ℝ}
    (hP : ∀ i j, 0 < P i j ∧ P i j < 1) (ca cr : Fin s → ℕ) :
    effectiveDomain P ca cr = simplex v := by
  ext w
  refine ⟨fun h => h.1, fun hw => ⟨hw, fun i => ?_⟩⟩
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra h
    push Not at h
    have : ∑ j, w j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hw.1 j)
    linarith [hw.2]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact Finset.sum_pos' (fun k _ => mul_nonneg (hP i k).1.le (hw.1 k))
      ⟨j, Finset.mem_univ _, mul_pos (hP i j).1 hj⟩
  · have h : 0 < ∑ k, (1 - P i k) * w k :=
      Finset.sum_pos' (fun k _ => mul_nonneg (sub_pos.2 (hP i k).2).le (hw.1 k))
        ⟨j, Finset.mem_univ _, mul_pos (sub_pos.2 (hP i j).2) hj⟩
    rw [sum_one_sub_mul P hw.2] at h
    linarith

-- For a signature matrix with entries in `[0, 1]`, the likelihood is log-concave on the simplex:
-- the log-likelihood, read with `log 0 = -∞`, is concave on the whole simplex.
theorem likelihood_rpow_mul_rpow_le {P : Matrix (Fin s) (Fin v) ℝ}
    (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1) (ca cr : Fin s → ℕ) {x y : Fin v → ℝ}
    (hx : x ∈ simplex v) (hy : y ∈ simplex v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    likelihood P ca cr x ^ a * likelihood P ca cr y ^ b ≤ likelihood P ca cr (a • x + b • y) := by
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simp
  rcases hb.eq_or_lt with rfl | hb'
  · obtain rfl : a = 1 := by linarith
    simp
  have hxy : a • x + b • y ∈ simplex v := convex_simplex v hx hy ha hb hab
  have hL := likelihood_nonneg hP ca cr hxy
  by_cases hxD : x ∈ effectiveDomain P ca cr
  · by_cases hyD : y ∈ effectiveDomain P ca cr
    · have hD := convex_effectiveDomain P ca cr hxD hyD ha hb hab
      have hc := (concaveOn_logLikelihood P ca cr).2 hxD hyD ha hb hab
      simp only [smul_eq_mul] at hc
      have hLx := likelihood_pos hxD
      have hLy := likelihood_pos hyD
      rw [← Real.log_le_log_iff (mul_pos (Real.rpow_pos_of_pos hLx a)
          (Real.rpow_pos_of_pos hLy b)) (likelihood_pos hD),
        Real.log_mul (Real.rpow_pos_of_pos hLx a).ne' (Real.rpow_pos_of_pos hLy b).ne',
        Real.log_rpow hLx, Real.log_rpow hLy, log_likelihood hxD, log_likelihood hyD,
        log_likelihood hD]
      have hC : a * (logLikelihood P ca cr x + ∑ i, log ((ca i + cr i).choose (ca i))) +
            b * (logLikelihood P ca cr y + ∑ i, log ((ca i + cr i).choose (ca i))) =
          a * logLikelihood P ca cr x + b * logLikelihood P ca cr y +
            ∑ i, log ((ca i + cr i).choose (ca i)) := by
        linear_combination (∑ i, log ((ca i + cr i).choose (ca i) : ℝ)) * hab
      rw [hC]
      linarith
    · rw [likelihood_eq_zero hP hy hyD, Real.zero_rpow hb'.ne', mul_zero]
      exact hL
  · rw [likelihood_eq_zero hP hx hxD, Real.zero_rpow ha'.ne', zero_mul]
    exact hL

/-! ### Maximum likelihood -/

-- The likelihood is continuous.
theorem continuous_likelihood (P : Matrix (Fin s) (Fin v) ℝ) (ca cr : Fin s → ℕ) :
    Continuous (likelihood P ca cr) := by
  unfold likelihood
  fun_prop

-- For a signature matrix with entries in `[0, 1]`, moving from a point of the simplex towards a
-- point of the effective domain enters the effective domain.
private lemma combo_mem_effectiveDomain {P : Matrix (Fin s) (Fin v) ℝ}
    (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1) {ca cr : Fin s → ℕ} {w d : Fin v → ℝ}
    (hw : w ∈ simplex v) (hd : d ∈ effectiveDomain P ca cr) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hab : a + b = 1) : a • w + b • d ∈ effectiveDomain P ca cr := by
  refine ⟨convex_simplex v hw hd.1 ha hb.le hab, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [mulVec_combo]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mulVec_mem_Icc hP hw i).1)
      (mul_pos hb ((hd.2 i).1 h))
  · rw [mulVec_combo]
    calc a * (P *ᵥ w) i + b * (P *ᵥ d) i < a * 1 + b * 1 :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (mulVec_mem_Icc hP hw i).2 ha)
            (mul_lt_mul_of_pos_left ((hd.2 i).2 h) hb)
      _ = 1 := by linarith

-- For a signature matrix with entries in `[0, 1]` and a nonempty effective domain, the maximizers
-- of the likelihood on the simplex are the maximizers of `ℓ` on the effective domain.
theorem isMaxOn_likelihood_iff {P : Matrix (Fin s) (Fin v) ℝ}
    (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1) {ca cr : Fin s → ℕ}
    (hD : (effectiveDomain P ca cr).Nonempty) (w : Fin v → ℝ) :
    (w ∈ simplex v ∧ IsMaxOn (likelihood P ca cr) (simplex v) w) ↔
      (w ∈ effectiveDomain P ca cr ∧
        IsMaxOn (logLikelihood P ca cr) (effectiveDomain P ca cr) w) := by
  obtain ⟨d, hd⟩ := hD
  constructor
  · rintro ⟨hw, hmax⟩
    have hwD : w ∈ effectiveDomain P ca cr := by
      by_contra hwD
      have h1 := isMaxOn_iff.1 hmax d hd.1
      rw [likelihood_eq_zero hP hw hwD] at h1
      linarith [likelihood_pos hd]
    refine ⟨hwD, isMaxOn_iff.2 fun x hx => ?_⟩
    have h := Real.log_le_log (likelihood_pos hx) (isMaxOn_iff.1 hmax x hx.1)
    rw [log_likelihood hx, log_likelihood hwD] at h
    linarith
  · rintro ⟨hwD, hmax⟩
    refine ⟨hwD.1, isMaxOn_iff.2 fun x hx => ?_⟩
    by_cases hxD : x ∈ effectiveDomain P ca cr
    · rw [← Real.log_le_log_iff (likelihood_pos hxD) (likelihood_pos hwD), log_likelihood hxD,
        log_likelihood hwD]
      linarith [isMaxOn_iff.1 hmax x hxD]
    · rw [likelihood_eq_zero hP hx hxD]
      exact (likelihood_pos hwD).le

-- For a signature matrix with entries in `[0, 1]`, every local maximizer of the likelihood on the
-- simplex is a global maximizer.
theorem isMaxOn_of_isLocalMaxOn_likelihood {P : Matrix (Fin s) (Fin v) ℝ}
    (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1) {ca cr : Fin s → ℕ} {w : Fin v → ℝ}
    (hw : w ∈ simplex v) (hloc : IsLocalMaxOn (likelihood P ca cr) (simplex v) w) :
    IsMaxOn (likelihood P ca cr) (simplex v) w := by
  by_cases hD : (effectiveDomain P ca cr).Nonempty
  · obtain ⟨d, hd⟩ := hD
    have hwD : w ∈ effectiveDomain P ca cr := by
      by_contra hwD
      have hT : Tendsto (fun t : ℝ => (1 - t) • w + t • d) (𝓝[>] 0) (𝓝[simplex v] w) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hc : Continuous fun t : ℝ => (1 - t) • w + t • d := by fun_prop
          have h0 := hc.tendsto 0
          simp only [sub_zero, one_smul, zero_smul, add_zero] at h0
          exact h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
          exact (combo_mem_effectiveDomain (a := 1 - t) (b := t) hP hw hd (by linarith [ht.2])
            ht.1 (by ring)).1
      obtain ⟨t, ht1, ht2⟩ := ((hT.eventually hloc).and (Ioc_mem_nhdsGT one_pos)).exists
      have hpos := likelihood_pos
        (combo_mem_effectiveDomain (a := 1 - t) (b := t) hP hw hd (by linarith [ht2.2]) ht2.1
          (by ring))
      rw [likelihood_eq_zero hP hw hwD] at ht1
      linarith
    have hlocℓ : IsLocalMaxOn (logLikelihood P ca cr) (effectiveDomain P ca cr) w := by
      filter_upwards [hloc.mono fun x hx => hx.1, self_mem_nhdsWithin] with x hx hxD
      have h := Real.log_le_log (likelihood_pos hxD) hx
      rw [log_likelihood hxD, log_likelihood hwD] at h
      linarith
    exact ((isMaxOn_likelihood_iff hP ⟨d, hd⟩ w).2
      ⟨hwD, IsMaxOn.of_isLocalMaxOn_of_concaveOn hwD hlocℓ (concaveOn_logLikelihood P ca cr)⟩).2
  · refine isMaxOn_iff.2 fun x hx => ?_
    rw [likelihood_eq_zero hP hx fun h => hD ⟨x, h⟩, likelihood_eq_zero hP hw fun h => hD ⟨w, h⟩]

-- For a signature matrix with entries in `[0, 1]`, a nonempty effective domain and `ℓ` strictly
-- concave on it, the likelihood has exactly one maximizer on the simplex.
theorem existsUnique_isMaxOn_likelihood {P : Matrix (Fin s) (Fin v) ℝ}
    (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1) {ca cr : Fin s → ℕ}
    (hD : (effectiveDomain P ca cr).Nonempty)
    (hstrict : StrictConcaveOn ℝ (effectiveDomain P ca cr) (logLikelihood P ca cr)) :
    ∃! w, w ∈ simplex v ∧ IsMaxOn (likelihood P ca cr) (simplex v) w := by
  have hS : (simplex v).Nonempty := hD.mono fun x (hx : x ∈ effectiveDomain P ca cr) => hx.1
  obtain ⟨w, hw, hmax⟩ := (isCompact_simplex v).exists_isMaxOn hS
    (continuous_likelihood P ca cr).continuousOn
  refine ⟨w, ⟨hw, hmax⟩, fun y hy => ?_⟩
  have h1 := (isMaxOn_likelihood_iff hP hD w).1 ⟨hw, hmax⟩
  have h2 := (isMaxOn_likelihood_iff hP hD y).1 hy
  exact hstrict.eq_of_isMaxOn h2.2 h1.2 h2.1 h1.1

-- For a signature matrix with entries in `[0, 1]`, the likelihood at a point of the simplex is the
-- probability of the counts under independent binomial sampling of the reads at each site.
theorem likelihood_eq_prod_binomial {P : Matrix (Fin s) (Fin v) ℝ}
    (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1) (ca cr : Fin s → ℕ) {w : Fin v → ℝ}
    (hw : w ∈ simplex v) :
    ∃ p : Fin s → unitInterval, (∀ i, (p i : ℝ) = (P *ᵥ w) i) ∧
      likelihood P ca cr w = ∏ i, (ProbabilityTheory.binomial (ca i + cr i) (p i)).real {ca i} := by
  refine ⟨fun i => ⟨(P *ᵥ w) i, mulVec_mem_Icc hP hw i⟩, fun i => rfl, ?_⟩
  rw [likelihood_eq_prod P ca cr hw.2]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ProbabilityTheory.binomial_real_singleton, Nat.add_sub_cancel_left]

/-! ### The statement of the page -/

/-- **Concave log-likelihood for variant proportions in pooled viral sequencing.**
Let `P` be an `s × v` signature matrix with entries in `[0, 1]`, `ca i` and `cr i` the alternate
and reference read counts at site `i`, `S = simplex v` the simplex of proportions `w`
(`w j ≥ 0`, `∑ j, w j = 1`), `L = likelihood P ca cr`, `ℓ = logLikelihood P ca cr` and
`D = effectiveDomain P ca cr` the set of `w ∈ S` with `(P *ᵥ w) i > 0` at every site with
`ca i > 0` and `(P *ᵥ w) i < 1` at every site with `cr i > 0`, where
`(P *ᵥ w) i = ∑ j, P i j * w j`. Then:

1. *Model.* For `w ∈ S`, every `(P *ᵥ w) i` lies in `[0, 1]` and
   `L(w) = ∏ i, P(Bin(ca i + cr i, (P *ᵥ w) i) = ca i)`, the probability of the counts when the
   `ca i + cr i` reads at each site independently carry the alternate allele with probability
   `(P *ᵥ w) i`, with Mathlib's binomial law `ProbabilityTheory.binomial`.
2. *Likelihood (Lemma 1).* `L(w) = 0` for `w ∈ S` outside `D`. For `w ∈ D`, `L(w) > 0` and
   `log L(w) = ℓ(w) + ∑ i, log (choose (ca i + cr i) (ca i))`: up to a constant that does not
   depend on `w`, the log-likelihood is `ℓ`.
3. *Concavity (Lemma 2).* `ℓ` is concave on `D` (`ConcaveOn`, which includes the convexity of
   `D`). On all of `S` the likelihood is log-concave: `L(x) ^ a * L(y) ^ b ≤ L(a • x + b • y)`
   for `x, y ∈ S` and `a, b ≥ 0` with `a + b = 1`. If every entry of `P` lies in `(0, 1)`, then
   `D = S`.
4. *Local maximizers.* Every local maximizer of `L` on `S` is a global maximizer of `L` on `S`,
   and every local maximizer of `ℓ` on `D` is a global maximizer of `ℓ` on `D`.
5. *Maximum likelihood as a convex program.* If `v > 0`, `L` attains its maximum on `S`. If `D`
   is nonempty, the maximizers of `L` on `S` are exactly the maximizers of `ℓ` on `D`.
6. *Uniqueness.* If `D` is nonempty and `ℓ` is strictly concave on `D`, `L` has exactly one
   maximizer on `S`. `ℓ` is strictly concave on `D` when the rows of `P` at the sites with reads
   have full column rank: `(P *ᵥ u) i = 0` at every site with `ca i + cr i > 0` only for `u = 0`.

The model, the likelihood `L` and Lemmas 1 and 2 are those of R. Valieris, R. Drummond,
A. Defelicibus, E. Dias-Neto, R. A. Rosales and I. T. Silva, *A mixture model for determining
SARS-Cov-2 variant composition in pooled samples*, arXiv:2110.01117 (2021), Section 2 and
Section 3.4, with proofs in its Appendix; the source states the concavity on all of `S`, where
`ℓ` is `-∞` at the points of `S` outside `D`. The source does not state items 4 to 6; it maximizes
`ℓ` over `S` as a convex program. -/
theorem concaveOn_logLikelihood_and_mle (P : Matrix (Fin s) (Fin v) ℝ)
    (hP : ∀ i j, P i j ∈ Icc (0 : ℝ) 1) (ca cr : Fin s → ℕ) :
    (∀ w ∈ simplex v, ∃ p : Fin s → unitInterval, (∀ i, (p i : ℝ) = (P *ᵥ w) i) ∧
        likelihood P ca cr w =
          ∏ i, (ProbabilityTheory.binomial (ca i + cr i) (p i)).real {ca i}) ∧
      (∀ w ∈ simplex v, w ∉ effectiveDomain P ca cr → likelihood P ca cr w = 0) ∧
      (∀ w ∈ effectiveDomain P ca cr, 0 < likelihood P ca cr w ∧
        log (likelihood P ca cr w) =
          logLikelihood P ca cr w + ∑ i, log ((ca i + cr i).choose (ca i))) ∧
      ConcaveOn ℝ (effectiveDomain P ca cr) (logLikelihood P ca cr) ∧
      (∀ x ∈ simplex v, ∀ y ∈ simplex v, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        likelihood P ca cr x ^ a * likelihood P ca cr y ^ b ≤
          likelihood P ca cr (a • x + b • y)) ∧
      ((∀ i j, 0 < P i j ∧ P i j < 1) → effectiveDomain P ca cr = simplex v) ∧
      (∀ w ∈ simplex v, IsLocalMaxOn (likelihood P ca cr) (simplex v) w →
        IsMaxOn (likelihood P ca cr) (simplex v) w) ∧
      (∀ w ∈ effectiveDomain P ca cr,
        IsLocalMaxOn (logLikelihood P ca cr) (effectiveDomain P ca cr) w →
          IsMaxOn (logLikelihood P ca cr) (effectiveDomain P ca cr) w) ∧
      (0 < v → ∃ w ∈ simplex v, IsMaxOn (likelihood P ca cr) (simplex v) w) ∧
      ((effectiveDomain P ca cr).Nonempty → ∀ w,
        (w ∈ simplex v ∧ IsMaxOn (likelihood P ca cr) (simplex v) w) ↔
          (w ∈ effectiveDomain P ca cr ∧
            IsMaxOn (logLikelihood P ca cr) (effectiveDomain P ca cr) w)) ∧
      ((effectiveDomain P ca cr).Nonempty →
        StrictConcaveOn ℝ (effectiveDomain P ca cr) (logLikelihood P ca cr) →
          ∃! w, w ∈ simplex v ∧ IsMaxOn (likelihood P ca cr) (simplex v) w) ∧
      ((∀ u : Fin v → ℝ, (∀ i, 0 < ca i + cr i → (P *ᵥ u) i = 0) → u = 0) →
        StrictConcaveOn ℝ (effectiveDomain P ca cr) (logLikelihood P ca cr)) :=
  ⟨fun _ hw => likelihood_eq_prod_binomial hP ca cr hw,
    fun _ hw hwD => likelihood_eq_zero hP hw hwD,
    fun _ hw => ⟨likelihood_pos hw, log_likelihood hw⟩,
    concaveOn_logLikelihood P ca cr,
    fun _ hx _ hy _ _ ha hb hab => likelihood_rpow_mul_rpow_le hP ca cr hx hy ha hb hab,
    fun h => effectiveDomain_eq_simplex h ca cr,
    fun _ hw hloc => isMaxOn_of_isLocalMaxOn_likelihood hP hw hloc,
    fun _ hw hloc => IsMaxOn.of_isLocalMaxOn_of_concaveOn hw hloc (concaveOn_logLikelihood P ca cr),
    fun hv => (isCompact_simplex v).exists_isMaxOn ⟨_, simplexCenter_mem_simplex hv.ne'⟩
      (continuous_likelihood P ca cr).continuousOn,
    fun hD w => isMaxOn_likelihood_iff hP hD w,
    fun hD hstrict => existsUnique_isMaxOn_likelihood hP hD hstrict,
    strictConcaveOn_logLikelihood P ca cr⟩

end Domains.Biology.Omics.PooledVariantComposition
