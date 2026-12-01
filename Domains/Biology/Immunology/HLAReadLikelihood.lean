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

For one locus, condition on the observed read pairs and their candidate-specific alignments.
The first call uses a population prior and a product of paired-read likelihoods. The second
call discounts reads shared with the first winner; it is a heuristic, not a joint genotype
posterior. We use the same `Fin 4` alphabet (A, C, G, T) and Phred error channel as
`ReadMixtureContamination`.

Source: S. A. Shukla et al., “Comprehensive analysis of cancer-associated somatic mutations
in class I HLA genes”, *Nature Biotechnology* **33** (11), 1152–1158 (2015), Online Methods,
“Allele inference” and “Ethnicity inference and prior probability estimation”,
<https://doi.org/10.1038/nbt.3344> (PMCID: PMC4747795).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Immunology.HLAReadLikelihood

open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open MathlibExt.Probability.Statistics.Bayesian
open scoped NNReal

/-- The emission probability of an observed base, marginalizing the sequencing-error indicator. -/
def emission (q : ℝ≥0) (ref obs : Fin 4) : ℝ :=
  ∑ e : Bool, errorProb q e * alleleCallProb ref e obs

/-- A match has mass `1 - ε`, and each of the three mismatches has mass `ε / 3`. -/
theorem emission_eq (q : ℝ≥0) (ref obs : Fin 4) :
    emission q ref obs = if obs = ref then 1 - phredErrorProb q else phredErrorProb q / 3 := by
  by_cases h : obs = ref <;> simp [emission, errorProb, alleleCallProb, h, div_eq_mul_inv]

/-- Summing over the four observed bases gives one, including at quality zero. -/
theorem sum_emission (q : ℝ≥0) (ref : Fin 4) : ∑ b, emission q ref b = 1 := by
  unfold emission
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, sum_alleleCallProb, mul_one] using sum_errorProb q

/-- The Phred error probability lies in `(0, 1]` for every nonnegative quality. -/
theorem phredErrorProb_mem_Ioc (q : ℝ≥0) : phredErrorProb q ∈ Set.Ioc 0 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _, phredErrorProb_le_one q⟩

/-- Increasing quality strictly decreases the sequencing-error probability. -/
theorem strictAnti_phredErrorProb : StrictAnti phredErrorProb := by
  intro q q' h
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  exact div_lt_div_of_pos_right (neg_lt_neg (show (q : ℝ) < q' from h)) (by norm_num)

/-- Increasing the quality of a matched base strictly improves its likelihood. -/
theorem strictMono_match (b : Fin 4) : StrictMono (fun q => emission q b b) := by
  intro q q' h
  simpa only [emission_eq, ite_true, sub_lt_sub_iff_left] using strictAnti_phredErrorProb h

/-- At quality zero a match has zero mass, but no emission mass is ever negative. -/
theorem emission_nonneg (q : ℝ≥0) (ref obs : Fin 4) : 0 ≤ emission q ref obs :=
  Finset.sum_nonneg fun e _ => mul_nonneg (errorProb_nonneg q e) (alleleCallProb_nonneg ref e obs)

/-- At strictly positive quality every one of the four observations has positive mass. -/
theorem emission_pos {q : ℝ≥0} (hq : 0 < q) (ref obs : Fin 4) : 0 < emission q ref obs := by
  rw [emission_eq]
  split
  · exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (neg_neg_of_pos (show 0 < (q : ℝ) from hq)) (by norm_num)))
  · exact div_pos (phredErrorProb_mem_Ioc q).1 (by norm_num)

/-- A sequenced end: the observed base and its Phred quality at each position. -/
structure ReadEnd where
  /-- Number of sequenced bases. -/
  length : ℕ
  /-- The base call, in A, C, G, T order. -/
  base : Fin length → Fin 4
  /-- Phred quality of the call. -/
  quality : Fin length → ℝ≥0

/-- Conditional sequence likelihood of an end aligned to the indicated reference bases. -/
def ReadEnd.likelihood (r : ReadEnd) (ref : Fin r.length → Fin 4) : ℝ :=
  ∏ i, emission (r.quality i) (ref i) (r.base i)

/-- A pair of observed ends with insert size. For each candidate allele an alignment supplies
reference bases for both ends; `none` means no paired alignment to that allele. -/
structure ReadPair (A : Type*) where
  /-- First sequenced end. -/
  left : ReadEnd
  /-- Second sequenced end. -/
  right : ReadEnd
  /-- Observed insert length. -/
  insertSize : ℕ
  /-- Candidate-specific aligned reference bases, in the orientation of the observed ends. -/
  alignment : A → Option ((Fin left.length → Fin 4) × (Fin right.length → Fin 4))

/-- Fraction of all insert lengths in the run equal to `d`; the empty run gives zero by
convention, not a distribution. The calibration run need not be restricted to HLA reads. -/
def insertFrequency (run : List ℕ) (d : ℕ) : ℝ := (run.count d : ℝ) / run.length

/-- Probability-scale fallback for an unaligned pair: one Q93 mismatch for every sequenced
base, with no insert-size factor. The paper's approximately `-23` per base is a *log* score. -/
def unalignedPenalty (n m : ℕ) : ℝ := (phredErrorProb 93 / 3) ^ (n + m)

/-- Exact log penalty, without rounding the per-base constant or assuming equal read lengths. -/
theorem log_unalignedPenalty (n m : ℕ) :
    Real.log (unalignedPenalty n m) = ((n + m : ℕ) : ℝ) * Real.log (phredErrorProb 93 / 3) :=
  Real.log_pow _ _

variable {A : Type*}

/-- Paired-read likelihood: independent end likelihoods times the empirical insert frequency
when aligned, and the length-dependent penalty otherwise. -/
def pairLikelihood (run : List ℕ) (r : ReadPair A) (a : A) : ℝ :=
  match r.alignment a with
  | some (x, y) => r.left.likelihood x * r.right.likelihood y * insertFrequency run r.insertSize
  | none => unalignedPenalty r.left.length r.right.length

/-- Both branches of the pair model are nonnegative, including unobserved insert sizes. -/
theorem pairLikelihood_nonneg (run : List ℕ) (r : ReadPair A) (a : A) :
    0 ≤ pairLikelihood run r a := by
  unfold pairLikelihood
  split
  · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => emission_nonneg ..)
      (Finset.prod_nonneg fun _ _ => emission_nonneg ..)) (by unfold insertFrequency; positivity)
  · exact pow_nonneg (div_nonneg (phredErrorProb_mem_Ioc 93).1.le (by norm_num)) _

/-- Likelihood of conditionally independent read pairs from one sample. POLYSOLVER keeps
only pairs aligned to at least one candidate, including pairs aligned to other candidates only.
This product also accepts unfiltered lists. A pair aligned to no candidate multiplies every
candidate's raw likelihood by the same positive `unalignedPenalty`. For nonempty paired sequence
this factor is less than one, so it reduces positive likelihoods but cancels in `posterior`.
An empty batch contributes one. -/
def cohortLikelihood (run : List ℕ) (reads : List (ReadPair A)) : A → ℝ :=
  batchLikelihood (reads.map (pairLikelihood run))

/-- Product form of the cohort likelihood, with one factor per pair, including repeats. -/
theorem cohortLikelihood_eq_prod (run : List ℕ) (reads : List (ReadPair A)) (a : A) :
    cohortLikelihood run reads a = (reads.map (fun r => pairLikelihood run r a)).prod := by
  simp [cohortLikelihood, batchLikelihood, List.map_map, Function.comp_def]

/-- Nonnegative mass for any batch of reads. -/
theorem cohortLikelihood_nonneg (run : List ℕ) (reads : List (ReadPair A)) (a : A) :
    0 ≤ cohortLikelihood run reads a := by
  rw [cohortLikelihood_eq_prod]
  apply List.prod_nonneg
  simpa using fun (r : ReadPair A) (_ : r ∈ reads) => pairLikelihood_nonneg run r a

variable [Fintype A]

/-- First-allele posterior for the sample's population prior. The denominator is the joint
read evidence, summed over candidate alleles, not the product of marginal read evidences.
At zero evidence this is the zero function, not a probability distribution. -/
def posterior (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)) : A → ℝ :=
  finitePosterior prior (cohortLikelihood run reads)

/-- The posterior is nonnegative for every nonnegative population prior. -/
theorem posterior_nonneg {prior : A → ℝ} (hp : ∀ a, 0 ≤ prior a) (run : List ℕ)
    (reads : List (ReadPair A)) (a : A) : 0 ≤ posterior prior run reads a :=
  finitePosterior_nonneg hp (cohortLikelihood_nonneg run reads) a

/-- With positive evidence the posterior sums to exactly one over candidate alleles. -/
theorem sum_posterior (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (h : 0 < finiteEvidence prior (cohortLikelihood run reads)) :
    ∑ a, posterior prior run reads a = 1 := sum_finitePosterior h.ne'

/-- A common positive rescaling of prior weights, cohort likelihoods, or both cancels out
of the posterior, even under the zero-evidence convention. Set either scale to one to leave
that component unchanged. -/
theorem posterior_rescale (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    finitePosterior (fun a => c * prior a) (fun a => d * cohortLikelihood run reads a) =
      posterior prior run reads := by
  funext a
  simp only [posterior, finitePosterior, finiteEvidence, mul_mul_mul_comm c _ d _, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (mul_pos hc hd).ne'

/-- A pair normally removed by the alignment filter contributes the same strictly positive
factor to every allele likelihood, so including it leaves the posterior unchanged. -/
theorem posterior_cons_of_unaligned (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (r : ReadPair A) (h : ∀ a, r.alignment a = none) :
    posterior prior run (r :: reads) = posterior prior run reads := by
  have hraw : cohortLikelihood run (r :: reads) = fun a =>
      unalignedPenalty r.left.length r.right.length * cohortLikelihood run reads a := by
    funext a
    simp [cohortLikelihood_eq_prod, pairLikelihood, h]
  have hpos : 0 < unalignedPenalty r.left.length r.right.length :=
    pow_pos (div_pos (phredErrorProb_mem_Ioc 93).1 (by norm_num)) _
  unfold posterior
  rw [hraw]
  simpa only [one_mul, posterior] using posterior_rescale prior run reads zero_lt_one hpos

/-- Updating candidate weights with one additional base call: increasing its quality cannot
lower the posterior of a matching candidate. Other candidates may match too. `weight` may
already incorporate the prior and every unchanged read or insert factor. Positive evidence
at both qualities excludes comparing a posterior to the zero-evidence convention. -/
theorem posterior_match_mono {weight : A → ℝ} (hw : ∀ a, 0 ≤ weight a)
    (ref : A → Fin 4) (b : Fin 4) {w : A} (hm : ref w = b) {q q' : ℝ≥0} (hq : q ≤ q')
    (he : 0 < finiteEvidence weight (fun a => emission q (ref a) b))
    (he' : 0 < finiteEvidence weight (fun a => emission q' (ref a) b)) :
    finitePosterior weight (fun a => emission q (ref a) b) w ≤
      finitePosterior weight (fun a => emission q' (ref a) b) w := by
  unfold finitePosterior
  apply (div_le_div_iff₀ he he').2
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

/-- With positive evidence the first MAP calls (ties included) are exactly the maximizers of
prior times the full cohort likelihood. -/
theorem isMaxOn_posterior_iff (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (h : 0 < finiteEvidence prior (cohortLikelihood run reads)) (w : A) :
    IsMaxOn (posterior prior run reads) Set.univ w ↔
      IsMaxOn (fun a => prior a * cohortLikelihood run reads a) Set.univ w := by
  simp only [isMaxOn_iff, posterior, finitePosterior, div_le_div_iff_of_pos_right h]

omit [Fintype A] in
/-- The log of a supported pair's likelihood splits into two sums of base log emissions and
one insert-size term when aligned. Each unaligned pair contributes its own log penalty. -/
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

/-- On positive support, the log posterior is the log prior plus one log likelihood per pair,
minus the log evidence common to every candidate. -/
theorem log_posterior {prior : A → ℝ} (run : List ℕ) (reads : List (ReadPair A)) (a : A)
    (hp : 0 < prior a) (hr : ∀ r ∈ reads, 0 < pairLikelihood run r a)
    (he : 0 < finiteEvidence prior (cohortLikelihood run reads)) :
    Real.log (posterior prior run reads a) = Real.log (prior a) +
      (reads.map (fun r => Real.log (pairLikelihood run r a))).sum -
      Real.log (finiteEvidence prior (cohortLikelihood run reads)) := by
  have hpos : ∀ x ∈ reads.map (fun r => pairLikelihood run r a), 0 < x := by simpa using hr
  have hl : 0 < cohortLikelihood run reads a := by
    rw [cohortLikelihood_eq_prod]
    exact List.prod_pos hpos
  rw [posterior, finitePosterior, Real.log_div (mul_pos hp hl).ne' he.ne',
    Real.log_mul hp.ne' hl.ne', cohortLikelihood_eq_prod,
    Real.log_list_prod (fun x hx => (hpos x hx).ne')]
  simp [Function.comp_def]

/-- Discount for a candidate `a` relative to the first winner `w`. Only a pair aligned to
both gets the likelihood ratio; in particular a candidate-only alignment retains weight one.
When both likelihoods vanish Lean's `0 / 0 = 0` convention leaves the contribution zero. -/
def secondWeight (run : List ℕ) (r : ReadPair A) (w a : A) : ℝ :=
  if (r.alignment a).isSome && (r.alignment w).isSome then
    pairLikelihood run r a / (pairLikelihood run r a + pairLikelihood run r w)
  else 1

omit [Fintype A] in
/-- The second-pass heuristic discounts, but never increases, a read's likelihood. -/
theorem secondWeight_mem_Icc (run : List ℕ) (r : ReadPair A) (w a : A) :
    secondWeight run r w a ∈ Set.Icc 0 1 := by
  have ha := pairLikelihood_nonneg run r a
  have hw := pairLikelihood_nonneg run r w
  unfold secondWeight
  split
  · exact ⟨div_nonneg ha (add_nonneg ha hw), div_le_one_of_le₀ (le_add_of_nonneg_right hw)
      (add_nonneg ha hw)⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Unnormalized second-call score. Apply the paper's factor on the likelihood scale:
`wₖ * (leftₖ * rightₖ) * P(D = dₖ)` for a shared alignment. The empirical insert factor
and the population prior enter once as before; an unaligned pair retains its penalty.
This is a ranking heuristic, not independent Bayesian evidence from a second sample. -/
def secondScore (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)) (w a : A) : ℝ :=
  prior a * (reads.map (fun r => pairLikelihood run r a * secondWeight run r w a)).prod

omit [Fintype A] in
/-- All second-pass changes to the first-pass unnormalized score factor into read discounts. -/
theorem secondScore_eq (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)) (w a : A) :
    secondScore prior run reads w a = prior a * cohortLikelihood run reads a *
      (reads.map (fun r => secondWeight run r w a)).prod := by
  rw [secondScore, List.prod_map_mul, cohortLikelihood_eq_prod, mul_assoc]

omit [Fintype A] in
/-- A nonnegative population prior gives a nonnegative second-pass score. -/
theorem secondScore_nonneg {prior : A → ℝ} (hp : ∀ a, 0 ≤ prior a) (run : List ℕ)
    (reads : List (ReadPair A)) (w a : A) : 0 ≤ secondScore prior run reads w a := by
  apply mul_nonneg (hp a) (List.prod_nonneg _)
  simpa using fun (r : ReadPair A) (_ : r ∈ reads) =>
    mul_nonneg (pairLikelihood_nonneg run r a) (secondWeight_mem_Icc run r w a).1

/-- The ordered calls require positive evidence: at zero evidence even a tie is not a call.
First maximize the normalized posterior, then maximize the reweighted score using that first
winner. Ties on supported data and homozygous calls are allowed. -/
def IsAlleleCall (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A)) (w a : A) : Prop :=
  0 < finiteEvidence prior (cohortLikelihood run reads) ∧
    IsMaxOn (posterior prior run reads) Set.univ w ∧
    IsMaxOn (secondScore prior run reads w) Set.univ a

/-- A nonempty finite candidate panel admits a two-pass call when its evidence is positive. -/
theorem exists_alleleCall [Nonempty A] (prior : A → ℝ) (run : List ℕ) (reads : List (ReadPair A))
    (he : 0 < finiteEvidence prior (cohortLikelihood run reads)) :
    ∃ w a, IsAlleleCall prior run reads w a := by
  obtain ⟨w, _, hw⟩ := Finset.univ.exists_max_image
    (fun a => prior a * cohortLikelihood run reads a) Finset.univ_nonempty
  obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (secondScore prior run reads w)
    Finset.univ_nonempty
  exact ⟨w, a, he, (isMaxOn_posterior_iff prior run reads he w).2
    (isMaxOn_iff.mpr fun i _ => hw i (Finset.mem_univ i)),
    isMaxOn_iff.mpr fun i _ => ha i (Finset.mem_univ i)⟩

end Domains.Biology.Immunology.HLAReadLikelihood
