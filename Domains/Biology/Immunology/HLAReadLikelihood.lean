/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.ReadMixtureContamination
public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior

/-!
# Read-likelihood posterior for HLA allele typing

For one HLA locus, the first call maximizes the population prior times the product of paired-read
likelihoods. The normalized posterior divides by the joint evidence over candidate alleles.
For the second call, subtract each pair's unaligned log baseline. Weight only its sequence gain
on shared alignments, not the empirical log insert frequency or the log prior. An unsupported
candidate scores minus infinity. This heuristic ranks second alleles; it is not a genotype law.

The Online Methods specify the shared-read fraction but do not separately define its score scale.
POLYSOLVER v1.0 uses centered sequence log scores for that fraction. Here the baseline is the
exact Q93 mismatch log probability, not the program's rounded −23 per base. The Methods preserve
the insert term; the v1.0 script adds it only inside its nonzero shared-score branch.

Source: S. A. Shukla et al., “Comprehensive analysis of cancer-associated somatic mutations
in class I HLA genes”, *Nature Biotechnology* **33** (11), 1152–1158 (2015), Online Methods,
“Allele inference” and “Ethnicity inference and prior probability estimation”,
<https://doi.org/10.1038/nbt.3344> (PMCID: PMC4747795). For the implementation, see POLYSOLVER v1.0,
[`second_allele_calculations.pl`](https://github.com/jason-weirather/hla-polysolver/blob/2f80b3459c9ba331aa01824a506e974c13fc290d/scripts/second_allele_calculations.pl#L120-L149).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Immunology.HLAReadLikelihood

open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open MathlibExt.Probability.Statistics.Bayesian
open scoped NNReal

/-- For an underlying base `ref`, an observed base `obs`, and Phred quality `q ≥ 0`, sum over the
two possible error states. The resulting probability is `1 − ε` if the bases agree and `ε/3`
otherwise, where `ε = 10^(-q/10)`.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def emission (q : ℝ≥0) (ref obs : Fin 4) : ℝ :=
  ∑ e : Bool, errorProb q e * alleleCallProb ref e obs

/-- At Phred quality `q ≥ 0`, write `ε = phredErrorProb q = 10^(-q/10)`. Marginalizing over the
sequencing-error indicator gives `1 − ε` for a match and `ε/3` for each mismatch.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem emission_eq (q : ℝ≥0) (ref obs : Fin 4) :
    emission q ref obs = if obs = ref then 1 - phredErrorProb q else phredErrorProb q / 3 := by
  by_cases h : obs = ref <;> simp [emission, errorProb, alleleCallProb, h, div_eq_mul_inv]

/-- For each fixed reference base and nonnegative Phred quality, the four observed-base masses sum
to `1`: one match has mass `1 − ε` and three mismatches have mass `ε/3`, where `ε =
10^(-q/10)`.

Source: Derived from the base-call model of Shukla et al. (2015), Online Methods, “Allele
inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem sum_emission (q : ℝ≥0) (ref : Fin 4) : ∑ b, emission q ref b = 1 := by
  unfold emission
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, sum_alleleCallProb, mul_one] using sum_errorProb q

/-- For a fixed matched base, its emission probability `1 − 10^(-q/10)` is strictly increasing in
the nonnegative Phred quality `q`.

Source: Derived from the base-call model of Shukla et al. (2015), Online Methods, “Allele
inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem strictMono_match (b : Fin 4) : StrictMono (fun q => emission q b b) := by
  intro q q' h
  simpa only [emission_eq, ite_true, sub_lt_sub_iff_left] using strictAnti_phredErrorProb h

/-- For any reference and observed bases and any nonnegative Phred quality, the emission
probability is nonnegative.

Source: Derived from the base-call model of Shukla et al. (2015), Online Methods, “Allele
inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem emission_nonneg (q : ℝ≥0) (ref obs : Fin 4) : 0 ≤ emission q ref obs :=
  Finset.sum_nonneg fun e _ => mul_nonneg (errorProb_nonneg q e) (alleleCallProb_nonneg ref e obs)

/-- For any reference and observed bases and strictly positive Phred quality `q`, the emission
probability is strictly positive: both `1 − 10^(-q/10)` and `10^(-q/10)/3` are positive.

Source: Derived from the base-call model of Shukla et al. (2015), Online Methods, “Allele
inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem emission_pos {q : ℝ≥0} (hq : 0 < q) (ref obs : Fin 4) : 0 < emission q ref obs := by
  rw [emission_eq]
  split
  · exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (neg_neg_of_pos (show 0 < (q : ℝ) from hq)) (by norm_num)))
  · exact div_pos (phredErrorProb_mem_Ioc q).1 (by norm_num)

/-- One sequenced end of a read pair: a length `n` in bases, an observed base, and a nonnegative
Phred quality for each of the `n` positions. Bases are encoded in A, C, G, T order.

Source: Data representation for Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
structure ReadEnd where
  /-- Number of observed base calls on this end, in bases.

  Source: Shukla et al. (2015), Online Methods, “Allele inference”,
  <https://doi.org/10.1038/nbt.3344>. -/
  length : ℕ
  /-- Observed base at each position on this end; `0,1,2,3` encode A, C, G, T, respectively.

  Source: Shukla et al. (2015), Online Methods, “Allele inference”,
  <https://doi.org/10.1038/nbt.3344>. -/
  base : Fin length → Fin 4
  /-- Nonnegative Phred quality `q` at each observed position, corresponding to error
  probability `10^(-q/10)`.

  Source: Shukla et al. (2015), Online Methods, “Allele inference”,
  <https://doi.org/10.1038/nbt.3344>. -/
  quality : Fin length → ℝ≥0

/-- For observed bases `bᵢ`, aligned reference bases `xᵢ`, and qualities `qᵢ`, positional
independence gives the end likelihood `∏ᵢ αᵢ`. With `εᵢ = 10^(-qᵢ/10)`, each `αᵢ` is `1 − εᵢ`
if `xᵢ = bᵢ` and `εᵢ/3` otherwise. The empty end has likelihood one.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def ReadEnd.likelihood (r : ReadEnd) (ref : Fin r.length → Fin 4) : ℝ :=
  ∏ i, emission (r.quality i) (ref i) (r.base i)

/-- Two sequenced ends and an observed insert length in bases. Each candidate allele supplies
either no paired alignment, or one vector of reference bases for each end in the orientation
of its observed calls.

Source: Data representation for Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
structure ReadPair (A : Type*) where
  /-- First sequenced end, with its own length, base calls and Phred qualities.

  Source: Shukla et al. (2015), Online Methods, “Allele inference”,
  <https://doi.org/10.1038/nbt.3344>. -/
  left : ReadEnd
  /-- Second sequenced end, with its own length, base calls and Phred qualities.

  Source: Shukla et al. (2015), Online Methods, “Allele inference”,
  <https://doi.org/10.1038/nbt.3344>. -/
  right : ReadEnd
  /-- Insert length of this paired observation in bases; the likelihood uses its frequency in
  the calibration run.

  Source: Shukla et al. (2015), Online Methods, “Allele inference”,
  <https://doi.org/10.1038/nbt.3344>. -/
  insertSize : ℕ
  /-- For each candidate, `none` if the pair does not align, otherwise a pair of reference-base
  vectors indexed by positions of the first and second ends, respectively.

  Source: Shukla et al. (2015), Online Methods, “Allele inference”,
  <https://doi.org/10.1038/nbt.3344>. -/
  alignment : A → Option ((Fin left.length → Fin 4) × (Fin right.length → Fin 4))

/-- The empirical probability of insert length `d` is `count(d)/N`, where `N` is the number of
insert lengths in the calibration run, not the number of pairs aligned to an HLA allele. An
empty run gives zero at every length by convention.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def insertFrequency (run : List ℕ) (d : ℕ) : ℝ := (run.count d : ℝ) / run.length

/-- An unaligned pair of lengths `n` and `m` receives likelihood `(10^(-93/10)/3)^(n+m)`: one Q93
mismatch factor per sequenced base, with no insert factor. This is a probability-scale factor,
not the rounded log penalty of −23 per base.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def unalignedPenalty (n m : ℕ) : ℝ := (phredErrorProb 93 / 3) ^ (n + m)

/-- For any end lengths `n,m` in bases, `log (unalignedPenalty n m) = (n+m) log(10^(-93/10)/3)`.
Here `log` is the natural logarithm; the per-base factor is the Q93 mismatch probability.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem log_unalignedPenalty (n m : ℕ) :
    Real.log (unalignedPenalty n m) = ((n + m : ℕ) : ℝ) * Real.log (phredErrorProb 93 / 3) :=
  Real.log_pow _ _

variable {A : Type*}

/-- For a pair aligned to allele `a`, the likelihood is `L₁ L₂ D`, the product of its two end
sequence likelihoods and the empirical frequency `D` of its insert length. Without a paired
alignment it is `(10^(-93/10)/3)^(n+m)` for the two end lengths `n,m`, independent of the
insert calibration.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def pairLikelihood (run : List ℕ) (r : ReadPair A) (a : A) : ℝ :=
  match r.alignment a with
  | some (x, y) => r.left.likelihood x * r.right.likelihood y * insertFrequency run r.insertSize
  | none => unalignedPenalty r.left.length r.right.length

/-- For every candidate, observed pair, and calibration run, the paired-read likelihood is
nonnegative, whether or not the pair aligns or its insert size occurs in the run.

Source: Derived from the paired-read model of Shukla et al. (2015), Online Methods, “Allele
inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem pairLikelihood_nonneg (run : List ℕ) (r : ReadPair A) (a : A) :
    0 ≤ pairLikelihood run r a := by
  unfold pairLikelihood
  split
  · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => emission_nonneg ..)
      (Finset.prod_nonneg fun _ _ => emission_nonneg ..)) (by unfold insertFrequency; positivity)
  · exact pow_nonneg (div_nonneg (phredErrorProb_mem_Ioc 93).1.le (by norm_num)) _

/-- For one sample and allele `a`, the conditionally independent read pairs have joint likelihood
`∏ₖ P(rₖ ∣ a)`, with one `pairLikelihood` factor per list entry, including repetitions. The
empty product is one. The input need not be filtered to pairs aligned to at least one allele.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def readsLikelihood (run : List ℕ) (reads : List (ReadPair A)) : A → ℝ :=
  batchLikelihood (reads.map (pairLikelihood run))

/-- The single-sample likelihood at `a` is the product of `pairLikelihood run r a` over all
entries `r` of the read list, with multiplicity. For the empty list the product is one.

Source: Product form of the model of Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem readsLikelihood_eq_prod (run : List ℕ) (reads : List (ReadPair A)) (a : A) :
    readsLikelihood run reads a = (reads.map (fun r => pairLikelihood run r a)).prod := by
  simp [readsLikelihood, batchLikelihood, List.map_map, Function.comp_def]

/-- For any allele, calibration run and list of read pairs from one sample, the product of that
allele’s paired-read likelihoods is nonnegative.

Source: Derived from the paired-read model of Shukla et al. (2015), Online Methods, “Allele
inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem readsLikelihood_nonneg (run : List ℕ) (reads : List (ReadPair A)) (a : A) :
    0 ≤ readsLikelihood run reads a := by
  rw [readsLikelihood_eq_prod]
  apply List.prod_nonneg
  simpa using fun (r : ReadPair A) (_ : r ∈ reads) => pairLikelihood_nonneg run r a

variable [Fintype A]

/-- For candidate `a` let `Lₐ = ∏ₖ P(rₖ ∣ a)` and let `fₐ` be its prior weight. The first-pass
posterior weight is `fₐ Lₐ / Z`, where `Z = ∑ᵦ fᵦ Lᵦ` over the finite panel. With nonnegative
weights and positive evidence this is a probability law. At `Z = 0` every weight is zero. This
joint normalization replaces the product of individual read marginals displayed in the source;
a common positive denominator does not affect the maximizing alleles.

Source: First-pass numerator from Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def posterior (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)) : A → ℝ :=
  finitePosterior prior (readsLikelihood run reads)

/-- If every allele in the finite panel has nonnegative prior weight, every first-pass posterior
weight is nonnegative for any read list and calibration run, including at zero evidence.

Source: Derived from the normalized first-pass model of Shukla et al. (2015), Online Methods,
“Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem posterior_nonneg {prior : A → ℝ} (hp : ∀ a, 0 ≤ prior a) (run : List ℕ)
    (reads : List (ReadPair A)) (a : A) : 0 ≤ posterior prior run reads a :=
  finitePosterior_nonneg hp (readsLikelihood_nonneg run reads) a

/-- If `Z = ∑ₐ fₐ Lₐ > 0`, where `fₐ` is the prior weight and `Lₐ` the product of paired-read
likelihoods, the normalized weights `fₐ Lₐ / Z` sum to one over the finite allele panel.

Source: Normalization of the first-pass scores from Shukla et al. (2015), Online Methods, “Allele
inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem sum_posterior (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (h : 0 < finiteEvidence prior (readsLikelihood run reads)) :
    ∑ a, posterior prior run reads a = 1 := sum_finitePosterior h.ne'

/-- Multiplying every prior weight by the same `c > 0` and every single-sample likelihood by the
same `d > 0` leaves the entire normalized posterior unchanged. This holds also at zero joint
evidence, where both normalized functions vanish.

Source: Normalization identity for the first-pass model of Shukla et al. (2015), Online Methods,
“Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem posterior_rescale (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    finitePosterior (fun a => c * prior a) (fun a => d * readsLikelihood run reads a) =
      posterior prior run reads := by
  funext a
  simp only [posterior, finitePosterior, finiteEvidence, mul_mul_mul_comm c _ d _, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (mul_pos hc hd).ne'

/-- Prepending a pair with no alignment to any candidate leaves every first-pass posterior weight
unchanged (by `readsLikelihood_eq_prod`, `pairLikelihood`, and `phredErrorProb_mem_Ioc`, its Q93
fallback multiplies all candidate likelihoods by the same strictly positive constant). No
positive-evidence assumption is required.

Source: Derived from the unaligned-pair rule of Shukla et al. (2015), Online Methods, “Allele
inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem posterior_cons_of_unaligned (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (r : ReadPair A) (h : ∀ a, r.alignment a = none) :
    posterior prior run (r :: reads) = posterior prior run reads := by
  have hraw : readsLikelihood run (r :: reads) = fun a =>
      unalignedPenalty r.left.length r.right.length * readsLikelihood run reads a := by
    funext a
    simp [readsLikelihood_eq_prod, pairLikelihood, h]
  have hpos : 0 < unalignedPenalty r.left.length r.right.length :=
    pow_pos (div_pos (phredErrorProb_mem_Ioc 93).1 (by norm_num)) _
  unfold posterior
  rw [hraw]
  simpa only [one_mul, posterior] using posterior_rescale prior run reads zero_lt_one hpos

/-- Fix nonnegative candidate weights and one observed base `b`. If candidate `w` has reference
base `b`, raising the call quality from `q` to `q′ ≥ q` cannot lower its normalized updated
weight. At each quality the update multiplies every candidate weight by its own base emission
and normalizes by their sum, assigning zero at zero evidence. Other candidates may match too.

Source: Monotonicity consequence of the emission model of Shukla et al. (2015), Online Methods,
“Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem posterior_match_mono {weight : A → ℝ} (hw : ∀ a, 0 ≤ weight a)
    (ref : A → Fin 4) (b : Fin 4) {w : A} (hm : ref w = b) {q q' : ℝ≥0} (hq : q ≤ q') :
    finitePosterior weight (fun a => emission q (ref a) b) w ≤
      finitePosterior weight (fun a => emission q' (ref a) b) w := by
  by_cases hz : weight w * emission q (ref w) b = 0
  · rw [finitePosterior_eq_zero_of_mul_eq_zero hz]
    exact finitePosterior_nonneg hw (fun _ => emission_nonneg ..) w
  have hwq := lt_of_le_of_ne (mul_nonneg (hw w) (emission_nonneg q (ref w) b)) (Ne.symm hz)
  have evidence_pos (t : ℝ≥0) (ht : q ≤ t) :
      0 < finiteEvidence weight (fun a => emission t (ref a) b) := by
    apply Finset.sum_pos' (fun a _ => mul_nonneg (hw a) (emission_nonneg ..))
    refine ⟨w, Finset.mem_univ _, hwq.trans_le ?_⟩
    rw [hm]
    exact mul_le_mul_of_nonneg_left ((strictMono_match b).monotone ht) (hw w)
  unfold finitePosterior
  apply (div_le_div_iff₀ (evidence_pos q le_rfl) (evidence_pos q' hq)).2
  simp only [finiteEvidence, Finset.mul_sum, hm]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : ref a = b
  · rw [ha]
    exact le_of_eq (by ring)
  · have hmis : emission q' (ref a) b ≤ emission q (ref a) b := by
      simp only [emission_eq, ite_eq_right (Ne.symm ha)]
      exact div_le_div_of_nonneg_right (strictAnti_phredErrorProb.antitone hq) (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((strictMono_match b).monotone hq) (hw w))
      (mul_le_mul_of_nonneg_left hmis (hw a)) (mul_nonneg (hw a) (emission_nonneg ..))
      (mul_nonneg (hw w) (emission_nonneg ..))

/-- For strictly positive joint evidence on a finite panel, `w` maximizes the normalized
first-pass posterior if and only if it maximizes `fₐ ∏ₖ P(rₖ ∣ a)`, with `fₐ` the candidate
prior. The equivalence includes ties.

Source: First-call rule of Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem isMaxOn_posterior_iff (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (h : 0 < finiteEvidence prior (readsLikelihood run reads)) (w : A) :
    IsMaxOn (posterior prior run reads) Set.univ w ↔
      IsMaxOn (fun a => prior a * readsLikelihood run reads a) Set.univ w := by
  simp only [isMaxOn_iff, posterior, finitePosterior, div_le_div_iff_of_pos_right h]

omit [Fintype A] in
/-- Assume the paired-read likelihood is nonzero. For a candidate alignment its natural log is the
sum of the log base-emission probabilities on both ends plus the log empirical insert
frequency. Without an alignment it equals `(n+m) log(10^(-93/10)/3)` for the pair’s two end
lengths.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem log_pairLikelihood (run : List ℕ) (r : ReadPair A) (a : A)
    (h : pairLikelihood run r a ≠ 0) :
    Real.log (pairLikelihood run r a) = match r.alignment a with
      | some (x, y) => (∑ i, Real.log (emission (r.left.quality i) (x i) (r.left.base i))) +
          (∑ j, Real.log (emission (r.right.quality j) (y j) (r.right.base j))) +
          Real.log (insertFrequency run r.insertSize)
      | none => ((r.left.length + r.right.length : ℕ) : ℝ) * Real.log (phredErrorProb 93 / 3) := by
  cases ha : r.alignment a with
  | none => simp [pairLikelihood, ha, log_unalignedPenalty]
  | some xy =>
    obtain ⟨x, y⟩ := xy
    simp only [pairLikelihood, ha] at h ⊢
    obtain ⟨hxy, hi⟩ := mul_ne_zero_iff.mp h
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
    rw [Real.log_mul hxy hi, Real.log_mul hx hy, ReadEnd.likelihood, ReadEnd.likelihood,
      Real.log_prod (Finset.prod_ne_zero_iff.mp hx), Real.log_prod (Finset.prod_ne_zero_iff.mp hy)]

/-- If candidate `a` has positive prior `fₐ`, each observed pair has positive likelihood under
`a`, and joint evidence `Z = ∑ᵦ fᵦ ∏ₖ P(rₖ ∣ b)` is positive, then `log P(a ∣ reads) = log fₐ
+ ∑ₖ log P(rₖ ∣ a) − log Z`. All logarithms are natural.

Source: Log score of Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
theorem log_posterior {prior : A → ℝ} (run : List ℕ) (reads : List (ReadPair A)) (a : A)
    (hp : 0 < prior a) (hr : ∀ r ∈ reads, 0 < pairLikelihood run r a)
    (he : 0 < finiteEvidence prior (readsLikelihood run reads)) :
    Real.log (posterior prior run reads a) = Real.log (prior a) +
      (reads.map (fun r => Real.log (pairLikelihood run r a))).sum -
      Real.log (finiteEvidence prior (readsLikelihood run reads)) := by
  have hpos : ∀ x ∈ reads.map (fun r => pairLikelihood run r a), 0 < x := by simpa using hr
  have hl : 0 < readsLikelihood run reads a := by
    rw [readsLikelihood_eq_prod]
    exact List.prod_pos hpos
  rw [posterior, finitePosterior, Real.log_div (mul_pos hp hl).ne' he.ne',
    Real.log_mul hp.ne' hl.ne', readsLikelihood_eq_prod,
    Real.log_list_prod (fun x hx => (hpos x hx).ne')]
  simp [Function.comp_def]

/-- For a pair aligned to allele `a`, let `p` be the product of the two end likelihoods and
`u = (10^(-93/10)/3)^(n+m)` the fallback for ends of lengths `n,m`. Its sequence gain is
`log p − log u` if `p > 0`. An unaligned pair has gain zero. An impossible alignment (`p = 0`)
gets zero gain for computing shares, but disqualifies its candidate in the second-pass score.
Insert frequency is not part of the gain, and the baseline uses the exact Q93 mismatch
probability rather than a rounded constant.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def sequenceGain (r : ReadPair A) (a : A) : ℝ :=
  match r.alignment a with
  | none => 0
  | some (x, y) =>
    let p := r.left.likelihood x * r.right.likelihood y
    if 0 < p then Real.log p - Real.log (unalignedPenalty r.left.length r.right.length) else 0

private theorem emission_floor {q : ℝ≥0} (hq : q ∈ Set.Icc 1 93) (ref obs : Fin 4) :
    phredErrorProb 93 / 3 ≤ emission q ref obs := by
  rw [emission_eq]
  split
  · have h₁ : phredErrorProb 1 ≤ 9 / 10 := by
      apply le_of_pow_le_pow_left₀ (n := 10) (by decide) (by norm_num)
      rw [phredErrorProb, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h₉₃ : phredErrorProb 93 ≤ 1 / 10 := by
      calc phredErrorProb 93 ≤ phredErrorProb 10 := strictAnti_phredErrorProb.antitone (by norm_num)
           _ = 1 / 10 := by norm_num [phredErrorProb]
    linarith [strictAnti_phredErrorProb.antitone hq.1]
  · exact div_le_div_of_nonneg_right (strictAnti_phredErrorProb.antitone hq.2) (by norm_num)

private theorem end_floor (r : ReadEnd) (x : Fin r.length → Fin 4)
    (h : ∀ i, r.quality i ∈ Set.Icc 1 93) :
    (phredErrorProb 93 / 3) ^ r.length ≤ r.likelihood x := by
  have hf : 0 ≤ phredErrorProb 93 / 3 := by positivity [phredErrorProb_nonneg 93]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ReadEnd.likelihood] using
    Finset.prod_le_prod₀ (s := Finset.univ)
    (fun (_ : Fin r.length) _ => hf) (fun i _ => emission_floor (h i) (x i) (r.base i))

omit [Fintype A] in
/-- For two ends whose base qualities all lie in `[1, 93]`, the sequence gain of any candidate
is nonnegative: each emission is at least the Q93 mismatch probability, `10^(-93/10)/3`.

Source: Consequence of the emission model in Shukla et al. (2015), Online Methods,
“Allele inference”, <https://doi.org/10.1038/nbt.3344>. -/
theorem sequenceGain_nonneg (r : ReadPair A) (a : A)
    (hl : ∀ i, r.left.quality i ∈ Set.Icc 1 93) (hr : ∀ i, r.right.quality i ∈ Set.Icc 1 93) :
    0 ≤ sequenceGain r a := by
  unfold sequenceGain
  split
  · exact le_rfl
  · rename_i x y _
    dsimp only
    split
    · have hf := div_pos (phredErrorProb_mem_Ioc 93).1 (by norm_num : (0 : ℝ) < 3)
      apply sub_nonneg.mpr
      apply Real.log_le_log
        (show 0 < unalignedPenalty r.left.length r.right.length from pow_pos hf _)
      rw [unalignedPenalty, pow_add]
      exact mul_le_mul (end_floor _ x hl) (end_floor _ y hr) (pow_nonneg hf.le _)
        ((pow_nonneg hf.le _).trans (end_floor _ x hl))
    · exact le_rfl

/-- A pair aligned to both the candidate `a` and first winner `w` has weight `Sₐ/(Sₐ+S𝓌)`,
where each `S` is the sequence log likelihood above the pair's unaligned baseline, without
insert frequency (`sequenceGain`), matching the POLYSOLVER v1.0 implementation's use of shared
sequence log scores in this fraction. A zero denominator gives weight zero. All other pairs have
weight one; a pair unaligned to `a` contributes zero to its centered score.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def secondWeight (r : ReadPair A) (w a : A) : ℝ :=
  if (r.alignment a).isSome && (r.alignment w).isSome then
    sequenceGain r a / (sequenceGain r a + sequenceGain r w)
  else 1

omit [Fintype A] in
/-- If the sequence gains of the candidate and the first winner are both nonnegative,
the candidate's second-pass read weight lies in `[0,1]`, including when both gains are zero.

Source: Consequence of the shared-read fraction of Shukla et al. (2015), Online Methods,
“Allele inference”, <https://doi.org/10.1038/nbt.3344>. -/
theorem secondWeight_mem_Icc (r : ReadPair A) (w a : A)
    (ha : 0 ≤ sequenceGain r a) (hw : 0 ≤ sequenceGain r w) :
    secondWeight r w a ∈ Set.Icc 0 1 := by
  unfold secondWeight
  split
  · exact ⟨div_nonneg ha (add_nonneg ha hw), div_le_one_of_le₀ (le_add_of_nonneg_right hw)
      (add_nonneg ha hw)⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- After choosing `w`, score candidate `a` by `log fₐ + ∑ (ωₖ Sₖ + log Dₖ)` over its aligned
pairs: `fₐ` is its prior weight, `Sₖ` the sequence log likelihood above the pair's Q93 fallback,
`ωₖ` its shared-read weight and `Dₖ` the run frequency of its insert size. Unaligned pairs
contribute zero after centering. Only sequence gains are reweighted; the empirical insert term is
retained on every aligned pair as specified in the Methods, and this is a ranking heuristic rather
than a diploid posterior. A nonpositive prior or zero pair likelihood gives `⊥` (minus infinity),
below every finite score, not `log 0 = 0`.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344>. -/
def secondScore (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)) (w a : A) : WithBot ℝ :=
  if 0 < prior a ∧ ∀ r ∈ reads, 0 < pairLikelihood run r a then
    ↑(Real.log (prior a) + (reads.map (fun r => secondWeight r w a * sequenceGain r a +
      if (r.alignment a).isSome then Real.log (insertFrequency run r.insertSize) else 0)).sum)
  else ⊥

omit [Fintype A] in
/-- With positive candidate prior and positive likelihood for every observed pair, the finite
second-pass score splits into the log prior, the sum of weighted sequence gains, and the sum
of unweighted log insert frequencies on candidate alignments. Unaligned pairs have zero gain.

Source: Algebraic decomposition of the heuristic in Shukla et al. (2015), Online Methods,
“Allele inference”, <https://doi.org/10.1038/nbt.3344>. -/
theorem secondScore_eq (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)) (w a : A)
    (hp : 0 < prior a) (hr : ∀ r ∈ reads, 0 < pairLikelihood run r a) :
    secondScore prior run reads w a = ↑(Real.log (prior a) +
      (reads.map (fun r => secondWeight r w a * sequenceGain r a)).sum +
      (reads.map (fun r => if (r.alignment a).isSome then
        Real.log (insertFrequency run r.insertSize) else 0)).sum) := by
  unfold secondScore
  split
  · rw [List.sum_map_add, add_assoc]
  · rename_i h
    exact (h ⟨hp, hr⟩).elim

omit [Fintype A] in
/-- The second-pass score is finite exactly when the candidate has positive prior and every
observed pair has positive likelihood under it. An unobserved insert size or impossible base
call in a candidate alignment therefore excludes that candidate, regardless of the read weight.

Source: Explicit support convention for the log-score model of Shukla et al. (2015), Online
Methods, “Allele inference”, <https://doi.org/10.1038/nbt.3344>. -/
theorem secondScore_ne_bot_iff (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (w a : A) : secondScore prior run reads w a ≠ ⊥ ↔
      0 < prior a ∧ ∀ r ∈ reads, 0 < pairLikelihood run r a := by
  unfold secondScore
  split <;> simp_all

/-- An ordered allele call `(w,a)` at one locus requires strictly positive joint evidence.
The first allele `w` maximizes the normalized single-allele posterior over all candidates;
`a` maximizes the centered second-pass log score computed with `w` as the first winner.
Ties and repeated alleles are allowed. There is no call at zero evidence.

Source: Shukla et al. (2015), Online Methods, “Allele inference”,
<https://doi.org/10.1038/nbt.3344> (two successive maximizations). -/
def IsAlleleCall (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)) (w a : A) : Prop :=
  0 < finiteEvidence prior (readsLikelihood run reads) ∧
    IsMaxOn (posterior prior run reads) Set.univ w ∧
    IsMaxOn (secondScore prior run reads w) Set.univ a

/-- Strictly positive joint evidence guarantees at least one ordered two-pass call on a finite
candidate panel: the evidence excludes an empty panel, and each score attains a maximum.

Source: Finite maximum argument for the rule of Shukla et al. (2015), Online Methods,
“Allele inference”, <https://doi.org/10.1038/nbt.3344>. -/
theorem exists_alleleCall (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (he : 0 < finiteEvidence prior (readsLikelihood run reads)) :
    ∃ w a, IsAlleleCall prior run reads w a := by
  obtain ⟨i, hi, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero he.ne'
  have hA : (Finset.univ : Finset A).Nonempty := ⟨i, hi⟩
  obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image
    (fun a => prior a * readsLikelihood run reads a) hA
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (secondScore prior run reads w) hA
  exact ⟨w, a, he, (isMaxOn_posterior_iff prior run reads he w).2
    (isMaxOn_iff.mpr fun i _ => hw i (Finset.mem_univ i)),
    isMaxOn_iff.mpr fun i _ => ha i (Finset.mem_univ i)⟩

end Domains.Biology.Immunology.HLAReadLikelihood
