/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ReadMixtureContamination
public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.PiLex

/-!
# Posterior correction of cell barcodes at Hamming distance one

In droplet single-cell RNA sequencing every read carries a cell barcode, a word of length `L`
over the DNA letters, and a whitelist `W` lists the barcodes that can occur. A sequencing error
can turn a whitelisted barcode into a word outside the whitelist. G. X. Y. Zheng et al. correct an
observed barcode `b` to a whitelisted barcode at Hamming distance one when its posterior
probability, which depends on the quality scores of the bases of `b` and on a prior over the
whitelist, is at least `0.975`, and, within one cell barcode and gene, they merge a UMI into a UMI
with more reads at Hamming distance one.

The file works over any finite alphabet `α` (the DNA letters are the case `|α| = 4`), with words
`Fin L → α`.

## Model

* `substitutionLikelihood e c b`: `P(b | c) = ∏ᵢ fᵢ` for words `b` and `c` and real numbers `eᵢ`,
  with `fᵢ = 1 - eᵢ` when `bᵢ = cᵢ` and `fᵢ = eᵢ / (|α| - 1)` otherwise. For `|α| ≥ 2` and
  `0 ≤ eᵢ ≤ 1` it is the likelihood of the observed word `b` given the true word `c` in the
  independent-substitution error model: base `i` is read wrongly with probability `eᵢ`,
  independently across positions, and a wrong base is uniform over the `|α| - 1` other letters.
* `barcodeCandidates W b`: the whitelisted words `C(b)` at Hamming distance one from `b`.
* `barcodePosterior W π e b c`: for real `π` and `eᵢ`, `π(c) P(b | c)` divided by the sum of
  `π(c') P(b | c')` over `c' ∈ C(b)`, for `c ∈ C(b)`, and `0` for `c ∉ C(b)`; it is the finite
  Bayes update `finitePosterior` of the weights `π` restricted to `C(b)` by the weights
  `P(b | ·)`, and `barcodePosterior_apply` gives the explicit form. For a prior `π ≥ 0` on `W`,
  `|α| ≥ 2`, `0 ≤ eᵢ ≤ 1` and a positive denominator it is Bayes' rule over the candidates.
* `correctBarcode W π Q b`: with the error probabilities `eᵢ = 10 ^ (-Qᵢ / 10)` of the base
  qualities `Qᵢ` (`ReadMixtureContamination.phredErrorProb`), the candidate of largest posterior,
  the lexicographically first among ties, when some candidate has positive prior weight and that
  posterior is at least `0.975`; `none` (no correction) otherwise.
* `umiCount r`: for one cell barcode and gene with `r u` reads of UMI `u`, the number of UMIs with
  reads that no UMI at Hamming distance one with more reads absorbs.

## Main results

* `substitutionLikelihood_spec`: for `0 ≤ eᵢ ≤ 1` the likelihood is nonnegative; for `|α| ≥ 2`
  it sums to `1` over the observed words; and for `b` differing from `c` exactly at position `i`
  it is `eᵢ / (|α| - 1) · ∏_{j ≠ i} (1 - eⱼ)`, which for `eᵢ ≠ 1` is
  `1 / (|α| - 1) · eᵢ / (1 - eᵢ) · ∏ⱼ (1 - eⱼ)`.
* `barcodePosterior_spec`: for `eⱼ < 1` the posterior of a candidate `c` is
  `π(c) o(c) / ∑_{c' ∈ C(b)} π(c') o(c')` with the odds `o(c) = e_{i(c)} / (1 - e_{i(c)})` at the
  position `i(c)` where `c` differs from `b`; for `π ≥ 0` on `W`, `0 < eⱼ < 1` and some candidate
  of positive prior, this denominator is positive, the posterior is nonnegative and it sums to `1`
  over `C(b)`; two candidates `c, c'` differing from `b` at the same position satisfy
  `Pr(c | b) π(c') = Pr(c' | b) π(c)`; and for `π ≥ 0` on `W` and `0 < eⱼ < 1`, of two
  candidates of the same positive prior the one whose differing position has the larger error
  probability has the larger posterior.
* `correctBarcode_spec`: for `π ≥ 0` on `W`, `b` is corrected to `c` exactly when `c` is a
  candidate of posterior at least `0.975`, left uncorrected exactly when no candidate reaches
  `0.975`, and at most one candidate reaches it.

## References

* [G. X. Y. Zheng et al., *Massively parallel digital transcriptional profiling of single cells*
  (Methods, section Alignment, barcode assignment and UMI counting)][zheng2017massively]

## Implementation notes

* The source's Methods section on alignment, barcode assignment and UMI counting bases the
  posterior on the quality scores of the bases of the observed barcode and on a prior for each
  candidate estimated from the counts of all observed barcodes, without writing out an error
  model. The independent-substitution model, with a wrong base uniform over the other letters, is
  an assumption made here, and `barcodePosterior_spec` derives the odds formula from it by Bayes'
  rule.
* The source picks the lexicographically first candidate when all candidates are equally probable;
  `correctBarcode` breaks every tie at the maximum lexicographically. For `π ≥ 0` on `W` the
  posteriors of the candidates sum to at most `1`, and `0.975 > 1 / 2`, so at most one candidate
  reaches the threshold (`correctBarcode_spec`) and neither tie-break ever acts.
* The prior `π` is any real function on words; only its values on `W` matter, and the posterior
  does not change when `π` is multiplied by a nonzero constant (`barcodePosterior_const_mul`), so
  read counts can serve as the prior directly.
* For the DNA letters `Fin 4` and Phred error probabilities, `substitutionLikelihood` is the product
  over positions of the single-base-call law of `ReadMixtureContamination` (`errorProb` and
  `alleleCallProb`): `substitutionLikelihood_eq_prod_alleleCallProb`. The test file checks that
  it is then also the read-end likelihood of `Domains.Biology.Immunology.HLAReadLikelihood`.
* `umiCount` takes the read counts `r` as given; the source applies the UMI rule to UMIs of base
  quality above `10` that are not homopolymers, a filter applied before `r` is formed.
* `umiCount` follows merges transitively. For UMIs `AA`, `AC` and `CC` with `10`, `5` and `2`
  reads, `AC` is merged into `AA` and `CC` into `AC`, so `umiCount` counts `1`; one round of
  correction followed by a count of the distinct corrected UMIs would count `2` (`AA` and `AC`).
  The test file checks the first count.
-/

@[expose] public section

open Finset
open scoped NNReal

namespace Domains.Biology.Omics.BarcodeCorrection

open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open MathlibExt.Probability.Statistics.Bayesian

section Model

variable {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}

/-- **Independent-substitution likelihood of an observed barcode.** Let $\alpha$ be a finite
alphabet with $|\alpha|$ letters, $L \ge 0$ an integer and $e_1, \dots, e_L$ real numbers. For words
$c = c_1 \cdots c_L$ and $b = b_1 \cdots b_L$ over $\alpha$, the likelihood of $b$ given $c$ is
$P(b \mid c) = \prod_{i=1}^{L} f_i$, where $f_i = 1 - e_i$ if $b_i = c_i$ and
$f_i = e_i / (|\alpha| - 1)$ if $b_i \ne c_i$.

For $|\alpha| \ge 2$ and $0 \le e_i \le 1$ this is the independent-substitution error model, with
$c$ the true barcode, $b$ the observed barcode and $e_i$ the error probability of base call $i$:
base $i$ of $c$ is read wrongly with probability $e_i$, independently across positions, and a
wrong base is each of the $|\alpha| - 1$ other letters with equal probability. The formula is read
for all real $e_i$. For the DNA letters $\{A, C, G, T\}$, $|\alpha| - 1 = 3$.

Source: introduced here, for the barcode posterior of [G. X. Y. Zheng et al., *Massively parallel
digital transcriptional profiling of single cells* (Methods, section Alignment, barcode assignment
and UMI counting)][zheng2017massively], which is based there on the quality scores of the bases of
the observed 14-base GemCode barcode, without an error model written out. -/
noncomputable def substitutionLikelihood (e : Fin L → ℝ) (c b : Fin L → α) : ℝ :=
  ∏ i, if b i = c i then 1 - e i else e i / ((Fintype.card α : ℝ) - 1)

omit [Fintype α] in
/-- **Whitelisted barcodes at Hamming distance one.** Let $W$ be a finite set of words of length
$L$ over an alphabet (the whitelist) and $b$ a word of length $L$ (the observed barcode). The
candidates for $b$ are the words of $W$ that differ from $b$ at exactly one position,
$C(b) = \{c \in W : d_H(b, c) = 1\}$, where the Hamming distance $d_H(b, c)$ is the number of
positions $i$ with $b_i \ne c_i$.

Source: introduced here, for the candidate barcodes of [G. X. Y. Zheng et al., *Massively parallel
digital transcriptional profiling of single cells* (Methods, section Alignment, barcode assignment
and UMI counting)][zheng2017massively], which are stated there for the 14-base GemCode barcodes:
the barcodes of the known list that differ from the observed barcode at exactly one position. -/
def barcodeCandidates (W : Finset (Fin L → α)) (b : Fin L → α) : Finset (Fin L → α) :=
  {c ∈ W | hammingDist b c = 1}

/-- **Posterior of a candidate barcode.** Let $W$ be a finite set of words of length $L$ over a
finite alphabet $\alpha$ with $|\alpha|$ letters, $\pi$ a real function on words (only its values on
$W$ matter), $e_1, \dots, e_L$ real numbers and $b$ a word of length $L$. Let
$C(b) = \{c \in W : d_H(b, c) = 1\}$, where $d_H(b, c)$ is the number of positions $i$ with
$b_i \ne c_i$, and for a word $c$ let
$P(b \mid c) = \prod_{i=1}^{L} f_i$, where $f_i = 1 - e_i$ if $b_i = c_i$ and
$f_i = e_i / (|\alpha| - 1)$ otherwise. The posterior of a word $c$ is

$$\Pr(c \mid b) = \frac{\pi(c)\, P(b \mid c)}{\sum_{c' \in C(b)} \pi(c')\, P(b \mid c')}$$

for $c \in C(b)$, and $\Pr(c \mid b) = 0$ for $c \notin C(b)$, with $x / 0$ read as $0$.

For a prior $\pi \ge 0$ on $W$, $|\alpha| \ge 2$, error probabilities $0 \le e_i \le 1$ and a
positive denominator, with $W$ the whitelist and $b$ the observed barcode, this is Bayes' rule for
the true barcode given $b$, conditional on the true barcode lying in $C(b)$, that is, on $b$ having
arisen from a whitelisted barcode by a single substitution; the formula is read for all real $\pi$
and $e_i$.

Source: introduced here, for the posterior of [G. X. Y. Zheng et al., *Massively parallel digital
transcriptional profiling of single cells* (Methods, section Alignment, barcode assignment and UMI
counting)][zheng2017massively], which is based there on the quality scores of the bases of the
observed 14-base GemCode barcode and on a prior for each candidate estimated from the counts of all
observed barcodes. -/
noncomputable def barcodePosterior (W : Finset (Fin L → α)) (π : (Fin L → α) → ℝ)
    (e : Fin L → ℝ) (b : Fin L → α) : (Fin L → α) → ℝ :=
  finitePosterior (fun c => if c ∈ barcodeCandidates W b then π c else 0)
    (fun c => substitutionLikelihood e c b)

/-- **UMI count of a cell barcode and gene.** Let $\alpha$ be a finite alphabet and $M \ge 0$ an
integer. For one cell barcode and one gene, let $r(u) \ge 0$ be the number of reads with UMI $u$,
a word of length $M$ over $\alpha$. A UMI $u$ with reads is merged into a UMI $u'$ at Hamming
distance one, $d_H(u, u') = 1$ (they differ at exactly one position), that has more reads,
$r(u') > r(u)$; reads that share the cell barcode, the UMI and the gene count once. The UMI count
is the number of UMIs with reads that are merged into no UMI:
$\#\{u : r(u) > 0 \text{ and } r(u') \le r(u) \text{ for every } u' \text{ with } d_H(u, u') = 1\}$.
Merges are followed transitively: a UMI merged into a UMI that is itself merged counts with the
latter, so along a chain of merges only its last UMI, which is merged into no UMI, is counted.

Source: introduced here, for the UMI correction of [G. X. Y. Zheng et al., *Massively parallel
digital transcriptional profiling of single cells* (Methods, section Alignment, barcode assignment
and UMI counting)][zheng2017massively], which is stated there for UMIs of $10$ bases ($5$ in some
libraries) whose base qualities exceed $10$ and that are not homopolymers: a UMI that differs at
one position from a UMI of the same cell barcode and gene with more reads is replaced by that UMI,
and read pairs that share the barcode, the UMI and the gene are marked as duplicates of one
another. -/
def umiCount {M : ℕ} (r : (Fin M → α) → ℕ) : ℕ :=
  #{u | 0 < r u ∧ ∀ u', hammingDist u u' = 1 → r u' ≤ r u}

omit [Fintype α] in
theorem mem_barcodeCandidates {W : Finset (Fin L → α)} {b c : Fin L → α} :
    c ∈ barcodeCandidates W b ↔ c ∈ W ∧ hammingDist b c = 1 := by
  simp [barcodeCandidates]

omit [Fintype α] in
-- Two words at Hamming distance one that differ at position `i` agree at every other position.
private theorem eq_of_hammingDist_eq_one {b c : Fin L → α} {i : Fin L}
    (h : hammingDist b c = 1) (hi : b i ≠ c i) {j : Fin L} (hj : j ≠ i) : b j = c j := by
  by_contra hne
  unfold hammingDist at h
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  have hi' : i ∈ ({k | b k ≠ c k} : Finset (Fin L)) := mem_filter.2 ⟨mem_univ _, hi⟩
  have hj' : j ∈ ({k | b k ≠ c k} : Finset (Fin L)) := mem_filter.2 ⟨mem_univ _, hne⟩
  rw [ha, mem_singleton] at hi' hj'
  exact hj (hj'.trans hi'.symm)

omit [DecidableEq α] in
-- A letter differing from another forces at least two letters.
private theorem one_lt_card_sub_one_pos {x y : α} (h : x ≠ y) :
    0 < (Fintype.card α : ℝ) - 1 := by
  have h1 : 1 < Fintype.card α := Fintype.one_lt_card_iff.2 ⟨x, y, h⟩
  have : (1 : ℝ) < Fintype.card α := by exact_mod_cast h1
  linarith

theorem substitutionLikelihood_nonneg {e : Fin L → ℝ} (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1)
    (c b : Fin L → α) : 0 ≤ substitutionLikelihood e c b := by
  refine prod_nonneg fun i _ => ?_
  split_ifs with h
  · linarith [(he i).2]
  · exact div_nonneg (he i).1 (one_lt_card_sub_one_pos h).le

theorem sum_substitutionLikelihood (e : Fin L → ℝ) (c : Fin L → α)
    (hα : 1 < Fintype.card α) : ∑ b, substitutionLikelihood e c b = 1 := by
  have hk : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card α := by exact_mod_cast hα
    linarith
  unfold substitutionLikelihood
  rw [← Fintype.prod_sum (fun i a => if a = c i then 1 - e i
    else e i / ((Fintype.card α : ℝ) - 1))]
  refine prod_eq_one fun i _ => ?_
  rw [sum_ite, filter_eq', ite_eq_left (mem_univ _), filter_ne', sum_const, sum_const,
    card_singleton, card_erase_of_mem (mem_univ _), card_univ, one_smul, nsmul_eq_mul,
    Nat.cast_sub hα.le, Nat.cast_one]
  field_simp
  ring

theorem substitutionLikelihood_of_hammingDist_eq_one (e : Fin L → ℝ) {b c : Fin L → α}
    {i : Fin L} (h : hammingDist b c = 1) (hi : b i ≠ c i) :
    substitutionLikelihood e c b =
      e i / ((Fintype.card α : ℝ) - 1) * ∏ j ∈ univ.erase i, (1 - e j) := by
  unfold substitutionLikelihood
  rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_right hi]
  congr 1
  exact prod_congr rfl fun j hj => ite_eq_left (eq_of_hammingDist_eq_one h hi (ne_of_mem_erase hj))

theorem substitutionLikelihood_eq_odds (e : Fin L → ℝ) {b c : Fin L → α} {i : Fin L}
    (h : hammingDist b c = 1) (hi : b i ≠ c i) (he : e i ≠ 1) :
    substitutionLikelihood e c b =
      1 / ((Fintype.card α : ℝ) - 1) * (e i / (1 - e i)) * ∏ j, (1 - e j) := by
  have h1 : (1 : ℝ) - e i ≠ 0 := sub_ne_zero.2 (Ne.symm he)
  rw [substitutionLikelihood_of_hammingDist_eq_one e h hi, ← mul_prod_erase univ _ (mem_univ i)]
  field_simp

/-- **Independent-substitution error model: normalization and one substitution.** Let $\alpha$ be
a finite alphabet with $|\alpha|$ letters, $e_1, \dots, e_L$ real numbers and $c$ a word of length
$L$ over $\alpha$. For a word $b$ of length $L$ let $P(b \mid c) = \prod_{i=1}^{L} f_i$, where
$f_i = 1 - e_i$ if $b_i = c_i$ and $f_i = e_i / (|\alpha| - 1)$ otherwise. Then:

1. if $0 \le e_i \le 1$ for every $i$, then $P(b \mid c) \ge 0$ for every word $b$;
2. if $|\alpha| \ge 2$, then $\sum_b P(b \mid c) = 1$, the sum running over all words $b$ of
   length $L$;
3. if $b$ differs from $c$ at exactly one position $i$, that is, the Hamming distance $d_H(b, c)$
   (the number of positions where $b$ and $c$ differ) is $1$ and $b_i \ne c_i$, then
   $P(b \mid c) = \frac{e_i}{|\alpha| - 1} \prod_{j \ne i} (1 - e_j)$, and if moreover $e_i \ne 1$,
   then $P(b \mid c) = \frac{1}{|\alpha| - 1} \cdot \frac{e_i}{1 - e_i} \prod_{j=1}^{L} (1 - e_j)$.

Source: derived here. -/
theorem substitutionLikelihood_spec (e : Fin L → ℝ) (c : Fin L → α) :
    ((∀ i, 0 ≤ e i ∧ e i ≤ 1) → ∀ b, 0 ≤ substitutionLikelihood e c b) ∧
      (1 < Fintype.card α → ∑ b, substitutionLikelihood e c b = 1) ∧
      ∀ (b : Fin L → α) (i : Fin L), hammingDist b c = 1 → b i ≠ c i →
        substitutionLikelihood e c b =
            e i / ((Fintype.card α : ℝ) - 1) * ∏ j ∈ univ.erase i, (1 - e j) ∧
          (e i ≠ 1 → substitutionLikelihood e c b =
            1 / ((Fintype.card α : ℝ) - 1) * (e i / (1 - e i)) * ∏ j, (1 - e j)) :=
  ⟨fun he b => substitutionLikelihood_nonneg he c b, sum_substitutionLikelihood e c,
    fun _ _ h hi => ⟨substitutionLikelihood_of_hammingDist_eq_one e h hi,
      substitutionLikelihood_eq_odds e h hi⟩⟩

-- For the DNA letters `Fin 4` and the Phred error probabilities `10 ^ (-Qᵢ / 10)`, the
-- independent-substitution likelihood is the product over the positions of the single-base-call
-- law of `ReadMixtureContamination`: the sum over the error indicator `ε` of `errorProb (Q i) ε`
-- times `alleleCallProb (c i) ε (b i)`.
theorem substitutionLikelihood_eq_prod_alleleCallProb (Q : Fin L → ℝ≥0) (c b : Fin L → Fin 4) :
    substitutionLikelihood (fun i => phredErrorProb (Q i)) c b =
      ∏ i, ∑ ε, errorProb (Q i) ε * alleleCallProb (c i) ε (b i) := by
  unfold substitutionLikelihood
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp only [errorProb, alleleCallProb, Fintype.card_fin, ↓reduceIte, Bool.false_eq_true]
  split_ifs
  · norm_num
  · norm_num
    ring

/-! ### The posterior -/

theorem barcodePosterior_apply (W : Finset (Fin L → α)) (π : (Fin L → α) → ℝ)
    (e : Fin L → ℝ) (b c : Fin L → α) :
    barcodePosterior W π e b c = if c ∈ barcodeCandidates W b then
      π c * substitutionLikelihood e c b /
        ∑ c' ∈ barcodeCandidates W b, π c' * substitutionLikelihood e c' b
    else 0 := by
  have hev : finiteEvidence (fun c => if c ∈ barcodeCandidates W b then π c else 0)
      (fun c => substitutionLikelihood e c b) =
      ∑ c' ∈ barcodeCandidates W b, π c' * substitutionLikelihood e c' b := by
    unfold finiteEvidence
    simp only [ite_mul, zero_mul]
    exact sum_ite_mem_eq _ _
  unfold barcodePosterior finitePosterior
  rw [hev]
  split_ifs with hc <;> simp [hc]

-- Scaling the prior by a nonzero constant leaves the posterior unchanged.
theorem barcodePosterior_const_mul (W : Finset (Fin L → α)) (π : (Fin L → α) → ℝ)
    (e : Fin L → ℝ) (b c : Fin L → α) {t : ℝ} (ht : t ≠ 0) :
    barcodePosterior W (fun w => t * π w) e b c = barcodePosterior W π e b c := by
  rw [barcodePosterior_apply, barcodePosterior_apply]
  split_ifs
  · simp_rw [mul_assoc t, ← mul_sum]
    exact mul_div_mul_left _ _ ht
  · rfl

theorem barcodePosterior_nonneg {W : Finset (Fin L → α)} {π : (Fin L → α) → ℝ}
    {e : Fin L → ℝ} (hπ : ∀ c ∈ W, 0 ≤ π c) (he : ∀ i, 0 ≤ e i ∧ e i ≤ 1) (b c : Fin L → α) :
    0 ≤ barcodePosterior W π e b c := by
  refine finitePosterior_nonneg (fun c => ?_) (fun c => substitutionLikelihood_nonneg he c b) c
  split_ifs with hc
  · exact hπ c (mem_barcodeCandidates.1 hc).1
  · exact le_rfl

theorem barcodePosterior_eq_zero_of_notMem (W : Finset (Fin L → α)) (π : (Fin L → α) → ℝ)
    (e : Fin L → ℝ) {b c : Fin L → α} (hc : c ∉ barcodeCandidates W b) :
    barcodePosterior W π e b c = 0 :=
  finitePosterior_eq_zero_of_mul_eq_zero (by simp [hc])

theorem sum_barcodePosterior (W : Finset (Fin L → α)) (π : (Fin L → α) → ℝ) (e : Fin L → ℝ)
    (b : Fin L → α)
    (h : ∑ c' ∈ barcodeCandidates W b, π c' * substitutionLikelihood e c' b ≠ 0) :
    ∑ c ∈ barcodeCandidates W b, barcodePosterior W π e b c = 1 := by
  rw [Fintype.sum_subset fun c hc => by_contra fun hc' =>
    hc (barcodePosterior_eq_zero_of_notMem W π e hc')]
  refine sum_finitePosterior ?_
  unfold finiteEvidence
  simp only [ite_mul, zero_mul]
  rwa [sum_ite_mem_eq]

theorem sum_barcodePosterior_le_one (W : Finset (Fin L → α)) (π : (Fin L → α) → ℝ)
    (e : Fin L → ℝ) (b : Fin L → α) :
    ∑ c ∈ barcodeCandidates W b, barcodePosterior W π e b c ≤ 1 := by
  by_cases h : ∑ c' ∈ barcodeCandidates W b, π c' * substitutionLikelihood e c' b = 0
  · rw [sum_congr rfl fun c hc => by rw [barcodePosterior_apply, ite_eq_left hc, h, div_zero]]
    simp
  · exact (sum_barcodePosterior W π e b h).le

theorem barcodePosterior_eq_odds (W : Finset (Fin L → α)) (π : (Fin L → α) → ℝ)
    (e : Fin L → ℝ) (b : Fin L → α) (i : (Fin L → α) → Fin L)
    (hi : ∀ c ∈ barcodeCandidates W b, b (i c) ≠ c (i c)) (he : ∀ j, e j < 1)
    {c : Fin L → α} (hc : c ∈ barcodeCandidates W b) :
    barcodePosterior W π e b c = π c * (e (i c) / (1 - e (i c))) /
      ∑ c' ∈ barcodeCandidates W b, π c' * (e (i c') / (1 - e (i c'))) := by
  set K := 1 / ((Fintype.card α : ℝ) - 1) * ∏ j, (1 - e j) with hK
  have hK0 : K ≠ 0 := mul_ne_zero (one_div_ne_zero (one_lt_card_sub_one_pos (hi c hc)).ne')
    (prod_ne_zero_iff.2 fun j _ => (sub_pos.2 (he j)).ne')
  have hP : ∀ c' ∈ barcodeCandidates W b,
      π c' * substitutionLikelihood e c' b = K * (π c' * (e (i c') / (1 - e (i c')))) := by
    intro c' hc'
    rw [substitutionLikelihood_eq_odds e (mem_barcodeCandidates.1 hc').2 (hi c' hc') (he _).ne,
      hK]
    ring
  rw [barcodePosterior_apply, ite_eq_left hc, hP c hc, sum_congr rfl hP, ← mul_sum]
  exact mul_div_mul_left _ _ hK0

-- The odds `x / (1 - x)` are strictly increasing on `x < 1`.
private theorem odds_lt_odds_iff {x y : ℝ} (hx : x < 1) (hy : y < 1) :
    x / (1 - x) < y / (1 - y) ↔ x < y := by
  rw [div_lt_div_iff₀ (sub_pos.2 hx) (sub_pos.2 hy)]
  constructor <;> intro h <;> nlinarith

/-- **Posterior of the candidate barcodes: the odds formula.** Let $W$ be a finite set of words of
length $L$ over a finite alphabet $\alpha$ with $|\alpha|$ letters, $\pi$ a real function on words,
$e_1, \dots, e_L$ real numbers and $b$ a word of length $L$. Let
$C(b) = \{c \in W : d_H(b, c) = 1\}$, where $d_H(b, c)$ is the number of positions where $b$ and
$c$ differ, and for $c \in C(b)$ let
$i(c)$ be the position where $c$ differs from $b$ ($i$ may be any function with
$b_{i(c)} \ne c_{i(c)}$ for every $c \in C(b)$). For a word $c$ let $P(b \mid c) = \prod_j f_j$,
where $f_j = 1 - e_j$ if $b_j = c_j$ and $f_j = e_j / (|\alpha| - 1)$ otherwise, let
$\Pr(c \mid b) = \pi(c) P(b \mid c) / \sum_{c' \in C(b)} \pi(c') P(b \mid c')$ for $c \in C(b)$ and
$\Pr(c \mid b) = 0$ otherwise, with $x / 0$ read as $0$, and for $c \in C(b)$ let
$o(c) = e_{i(c)} / (1 - e_{i(c)})$. Then:

1. if $e_j < 1$ for every $j$, then
   $\Pr(c \mid b) = \pi(c)\, o(c) / \sum_{c' \in C(b)} \pi(c')\, o(c')$ for every $c \in C(b)$;
2. if $\pi(c) \ge 0$ for every $c \in W$, $0 < e_j < 1$ for every $j$ and $\pi(c) > 0$ for some
   $c \in C(b)$, then $\sum_{c' \in C(b)} \pi(c')\, o(c') > 0$, $\Pr(c \mid b) \ge 0$ for every
   word $c$, and $\sum_{c \in C(b)} \Pr(c \mid b) = 1$;
3. two candidates $c, c' \in C(b)$ with $i(c) = i(c')$ satisfy
   $\Pr(c \mid b)\, \pi(c') = \Pr(c' \mid b)\, \pi(c)$, the statement that their posterior ratio
   equals their prior ratio with the ratios cross-multiplied;
4. if $\pi(c) \ge 0$ for every $c \in W$ and $0 < e_j < 1$ for every $j$, then two candidates
   $c, c' \in C(b)$ with the same prior $\pi(c) = \pi(c') > 0$ satisfy
   $\Pr(c \mid b) < \Pr(c' \mid b)$ if and only if $e_{i(c)} < e_{i(c')}$: of two such candidates,
   the one whose differing base has the larger error probability has the larger posterior.

Source: derived here. -/
theorem barcodePosterior_spec (W : Finset (Fin L → α)) (π : (Fin L → α) → ℝ) (e : Fin L → ℝ)
    (b : Fin L → α) (i : (Fin L → α) → Fin L)
    (hi : ∀ c ∈ barcodeCandidates W b, b (i c) ≠ c (i c)) :
    ((∀ j, e j < 1) → ∀ c ∈ barcodeCandidates W b, barcodePosterior W π e b c =
        π c * (e (i c) / (1 - e (i c))) /
          ∑ c' ∈ barcodeCandidates W b, π c' * (e (i c') / (1 - e (i c')))) ∧
      ((∀ c ∈ W, 0 ≤ π c) → (∀ j, 0 < e j ∧ e j < 1) → (∃ c ∈ barcodeCandidates W b, 0 < π c) →
        0 < ∑ c' ∈ barcodeCandidates W b, π c' * (e (i c') / (1 - e (i c'))) ∧
          (∀ c, 0 ≤ barcodePosterior W π e b c) ∧
          ∑ c ∈ barcodeCandidates W b, barcodePosterior W π e b c = 1) ∧
      (∀ c ∈ barcodeCandidates W b, ∀ c' ∈ barcodeCandidates W b, i c = i c' →
        barcodePosterior W π e b c * π c' = barcodePosterior W π e b c' * π c) ∧
      ((∀ c ∈ W, 0 ≤ π c) → (∀ j, 0 < e j ∧ e j < 1) →
        ∀ c ∈ barcodeCandidates W b, ∀ c' ∈ barcodeCandidates W b, 0 < π c → π c = π c' →
          (barcodePosterior W π e b c < barcodePosterior W π e b c' ↔ e (i c) < e (i c'))) := by
  -- The odds-formula denominator is positive under the hypotheses of items 2 and 4.
  have hden : (∀ c ∈ W, 0 ≤ π c) → (∀ j, 0 < e j ∧ e j < 1) →
      (∃ c ∈ barcodeCandidates W b, 0 < π c) →
        0 < ∑ c' ∈ barcodeCandidates W b, π c' * (e (i c') / (1 - e (i c'))) := by
    rintro hπ he ⟨c₀, hc₀, hπ₀⟩
    refine sum_pos' (fun c hc => mul_nonneg (hπ c (mem_barcodeCandidates.1 hc).1)
      (div_nonneg (he _).1.le (sub_pos.2 (he _).2).le)) ⟨c₀, hc₀, ?_⟩
    exact mul_pos hπ₀ (div_pos (he _).1 (sub_pos.2 (he _).2))
  refine ⟨fun he c hc => barcodePosterior_eq_odds W π e b i hi he hc,
    fun hπ he hex => ⟨hden hπ he hex, barcodePosterior_nonneg hπ (fun j => ⟨(he j).1.le,
      (he j).2.le⟩) b, sum_barcodePosterior W π e b ?_⟩, fun c hc c' hc' hcc' => ?_,
    fun hπ he c hc c' hc' hpos hπeq => ?_⟩
  · -- Item 2: the Bayes denominator is positive, since one term is.
    obtain ⟨c₀, hc₀, hπ₀⟩ := hex
    have he' : ∀ j, 0 ≤ e j ∧ e j ≤ 1 := fun j => ⟨(he j).1.le, (he j).2.le⟩
    refine (sum_pos' (fun c hc => mul_nonneg (hπ c (mem_barcodeCandidates.1 hc).1)
      (substitutionLikelihood_nonneg he' c b)) ⟨c₀, hc₀, mul_pos hπ₀ ?_⟩).ne'
    rw [substitutionLikelihood_of_hammingDist_eq_one e (mem_barcodeCandidates.1 hc₀).2
      (hi c₀ hc₀)]
    exact mul_pos (div_pos (he _).1 (one_lt_card_sub_one_pos (hi c₀ hc₀)))
      (prod_pos fun j _ => sub_pos.2 (he j).2)
  · -- Item 3: the two candidates have the same likelihood.
    have hP : substitutionLikelihood e c b = substitutionLikelihood e c' b := by
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = i c
      · subst hj
        rw [ite_eq_right (hi c hc), ite_eq_right (hcc' ▸ hi c' hc')]
      · rw [ite_eq_left (eq_of_hammingDist_eq_one (mem_barcodeCandidates.1 hc).2 (hi c hc) hj),
          ite_eq_left (eq_of_hammingDist_eq_one (mem_barcodeCandidates.1 hc').2 (hi c' hc')
            (hcc' ▸ hj))]
    rw [barcodePosterior_apply, ite_eq_left hc, barcodePosterior_apply, ite_eq_left hc', hP]
    ring
  · -- Item 4: compare the odds at the two differing positions.
    have hlt : ∀ j, e j < 1 := fun j => (he j).2
    have hD := hden hπ he ⟨c, hc, hpos⟩
    rw [barcodePosterior_eq_odds W π e b i hi hlt hc, barcodePosterior_eq_odds W π e b i hi hlt hc',
      div_lt_div_iff_of_pos_right hD, ← hπeq, mul_lt_mul_iff_right₀ hpos]
    exact odds_lt_odds_iff (hlt _) (hlt _)

end Model

/-! ### The correction rule -/

section Correction

variable {α : Type*} [Fintype α] [LinearOrder α] {L : ℕ}

/-- **Posterior correction of a cell barcode.** Let $\alpha$ be a finite alphabet with $|\alpha|$
letters and a linear order (for the DNA letters, $A < C < G < T$), $W$ a finite set of words of
length $L$ over $\alpha$ (the whitelist), $\pi$ a real function on words (the prior weights; only
their values on $W$ matter), $b$ a word of length $L$ (the observed barcode) and
$Q_1, \dots, Q_L \ge 0$ its base qualities, with the error probabilities $e_i = 10^{-Q_i/10}$.
Let $C(b) = \{c \in W : d_H(b, c) = 1\}$, where $d_H(b, c)$ is the number of positions $i$ with
$b_i \ne c_i$, and for $c \in C(b)$ let
$\Pr(c \mid b) = \pi(c) P(b \mid c) / \sum_{c' \in C(b)} \pi(c') P(b \mid c')$, with $x / 0$ read as
$0$, where $P(b \mid c) = \prod_{i=1}^{L} f_i$, $f_i = 1 - e_i$ if $b_i = c_i$ and
$f_i = e_i / (|\alpha| - 1)$ otherwise.

If some candidate $c \in C(b)$ has $\pi(c) > 0$ and the largest posterior $\Pr(c \mid b)$ over
$c \in C(b)$ is at least $0.975$, then $b$ is corrected to the candidate of largest posterior, the
first one in the lexicographic order of words when several share it (of two words, the one with
the smaller letter at the first position where they differ comes first). Otherwise, in particular
when $C(b)$ is empty or $\pi(c) = 0$ for every $c \in C(b)$, $b$ is left uncorrected.

Source: introduced here, for the barcode correction of [G. X. Y. Zheng et al., *Massively parallel
digital transcriptional profiling of single cells* (Methods, section Alignment, barcode assignment
and UMI counting)][zheng2017massively], which is stated there for the 14-base GemCode barcodes,
with a posterior based on the quality scores of the bases of the observed barcode and on a prior
for each candidate estimated from the counts of all observed barcodes: the barcode is changed to the
candidate of highest posterior when some candidate has posterior at least $0.975$, and the
candidate that comes first in lexical order is chosen when all candidates are equally probable. -/
noncomputable def correctBarcode (W : Finset (Fin L → α)) (π : (Fin L → α) → ℝ)
    (Q : Fin L → ℝ≥0) (b : Fin L → α) : Option (Fin L → α) :=
  let C := barcodeCandidates W b
  let p := barcodePosterior W π (fun i => phredErrorProb (Q i)) b
  if h : (∃ c ∈ C, 0 < π c) ∧ ∃ c ∈ C, (0.975 : ℝ) ≤ p c then
    some (ofLex (({c ∈ C | ∀ c' ∈ C, p c' ≤ p c}.map toLex.toEmbedding).min' (by
      obtain ⟨-, c₀, hc₀, -⟩ := h
      obtain ⟨m, hm, hmax⟩ := C.exists_max_image p ⟨c₀, hc₀⟩
      exact map_nonempty.2 ⟨m, mem_filter.2 ⟨hm, hmax⟩⟩)))
  else none

omit [Fintype α] in
-- The word whose lexicographic image is the least element of the lexicographic image of a nonempty
-- finite set of words lies in that set.
private theorem ofLex_min'_map_mem {s : Finset (Fin L → α)}
    (hs : (s.map toLex.toEmbedding).Nonempty) :
    ofLex ((s.map toLex.toEmbedding).min' hs) ∈ s := by
  obtain ⟨y, hy, hyx⟩ := mem_map.1 (min'_mem _ hs)
  rw [← hyx]
  exact hy

/-- **The correction rule picks the only candidate of posterior at least 0.975.** Let $\alpha$ be
a finite alphabet with $|\alpha|$ letters and a linear order, $W$ a finite set of words of length
$L$ over $\alpha$, $\pi$ a real function on words with $\pi(c) \ge 0$ for every $c \in W$, $b$ a
word of length $L$ with base qualities $Q_1, \dots, Q_L \ge 0$ and error probabilities
$e_i = 10^{-Q_i/10}$, $C(b) = \{c \in W : d_H(b, c) = 1\}$, where $d_H(b, c)$ is the number of
positions where $b$ and $c$ differ, and $\Pr(c \mid b) = \pi(c) P(b \mid c) / \sum_{c' \in C(b)}
\pi(c') P(b \mid c')$ for $c \in C(b)$, with $x / 0$ read as $0$, where
$P(b \mid c) = \prod_{i=1}^{L} f_i$, $f_i = 1 - e_i$ if $b_i = c_i$ and
$f_i = e_i / (|\alpha| - 1)$ otherwise. Correct $b$ as follows: if some $c \in C(b)$ has
$\pi(c) > 0$ and the largest posterior over $C(b)$ is at least $0.975$, correct $b$ to the
candidate of largest posterior, the lexicographically first one when several share it, and
otherwise leave $b$ uncorrected. Then $b$ is corrected to a word $c$ if and only if $c \in C(b)$
and $\Pr(c \mid b) \ge 0.975$; $b$ is left uncorrected if and only if $\Pr(c \mid b) < 0.975$ for
every $c \in C(b)$; and at most one $c \in C(b)$ has $\Pr(c \mid b) \ge 0.975$.

Source: derived here. -/
theorem correctBarcode_spec (W : Finset (Fin L → α)) {π : (Fin L → α) → ℝ}
    (hπ : ∀ c ∈ W, 0 ≤ π c) (Q : Fin L → ℝ≥0) (b : Fin L → α) :
    (∀ c, correctBarcode W π Q b = some c ↔ c ∈ barcodeCandidates W b ∧
        (0.975 : ℝ) ≤ barcodePosterior W π (fun i => phredErrorProb (Q i)) b c) ∧
      (correctBarcode W π Q b = none ↔ ∀ c ∈ barcodeCandidates W b,
        barcodePosterior W π (fun i => phredErrorProb (Q i)) b c < 0.975) ∧
      ∀ c ∈ barcodeCandidates W b, ∀ c' ∈ barcodeCandidates W b,
        (0.975 : ℝ) ≤ barcodePosterior W π (fun i => phredErrorProb (Q i)) b c →
        (0.975 : ℝ) ≤ barcodePosterior W π (fun i => phredErrorProb (Q i)) b c' → c = c' := by
  set C := barcodeCandidates W b with hC
  set p := barcodePosterior W π (fun i => phredErrorProb (Q i)) b with hp
  have he : ∀ i, 0 ≤ phredErrorProb (Q i) ∧ phredErrorProb (Q i) ≤ 1 := fun i =>
    ⟨(phredErrorProb_mem_Ioc (Q i)).1.le, (phredErrorProb_mem_Ioc (Q i)).2⟩
  have hp0 : ∀ c, 0 ≤ p c := barcodePosterior_nonneg hπ he b
  -- Two distinct candidates cannot both reach `0.975`: the posteriors sum to at most `1`.
  have huniq : ∀ c ∈ C, ∀ c' ∈ C, (0.975 : ℝ) ≤ p c → (0.975 : ℝ) ≤ p c' → c = c' := by
    intro c hc c' hc' h1 h2
    by_contra hne
    have := (add_le_sum (fun x _ => hp0 x) hc hc' hne).trans
      (sum_barcodePosterior_le_one W π _ b)
    norm_num at h1 h2
    linarith
  -- A candidate of posterior at least `0.975` has positive prior.
  have hprior : ∀ c ∈ C, (0.975 : ℝ) ≤ p c → 0 < π c := by
    intro c hc h1
    refine lt_of_le_of_ne (hπ c (mem_barcodeCandidates.1 hc).1) fun h0 => ?_
    have : p c = 0 := by rw [hp, barcodePosterior_apply, ite_eq_left hc, ← h0, zero_mul, zero_div]
    norm_num [this] at h1
  have hsome : ∀ c, correctBarcode W π Q b = some c ↔ c ∈ C ∧ (0.975 : ℝ) ≤ p c := by
    intro c
    simp only [correctBarcode]
    split_ifs with h
    · rw [Option.some_inj]
      obtain ⟨c₀, hc₀, h₀⟩ := h.2
      have hne : ({x ∈ C | ∀ c' ∈ C, p c' ≤ p x}.map toLex.toEmbedding).Nonempty := by
        obtain ⟨m, hm, hmax⟩ := C.exists_max_image p ⟨c₀, hc₀⟩
        exact map_nonempty.2 ⟨m, mem_filter.2 ⟨hm, hmax⟩⟩
      have hx := mem_filter.1 (ofLex_min'_map_mem hne)
      constructor
      · intro hxc
        rw [← hxc]
        exact ⟨hx.1, h₀.trans (hx.2 c₀ hc₀)⟩
      · rintro ⟨hc, hpc⟩
        exact huniq _ hx.1 c hc (hpc.trans (hx.2 c hc)) hpc
    · constructor
      · intro hc
        simp at hc
      · rintro ⟨hc, hpc⟩
        exact absurd ⟨⟨c, hc, hprior c hc hpc⟩, c, hc, hpc⟩ h
  refine ⟨hsome, ?_, huniq⟩
  rw [Option.eq_none_iff_forall_ne_some]
  constructor
  · intro hnone c hc
    exact lt_of_not_ge fun hpc => hnone c ((hsome c).2 ⟨hc, hpc⟩)
  · intro hall c hsc
    obtain ⟨hc, hpc⟩ := (hsome c).1 hsc
    exact absurd hpc (not_le.2 (hall c hc))

end Correction

end Domains.Biology.Omics.BarcodeCorrection
