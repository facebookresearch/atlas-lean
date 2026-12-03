/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.ExactTests.ClopperPearson
import Domains.Biology.CancerGenomics.DetectionPower
import Mathlib.Tactic.NormNum

/-!
# Purity-adjusted heterogeneity across tumor samples

Yates et al. compare observations of the same genes in several samples of one tumor. A variant
read count has a binomial sampling law. Its point estimate is the observed proportion; its upper
limit is obtained by inverting the lower tail at 5%. Sample purity is estimated by the arithmetic
mean of the point estimates, not by pooling the read counts. The pairwise distance compares two
point estimates, or a point estimate and the opposite upper limit, after dividing each by its own
sample's estimated purity. The index averages these distances over genes and unordered pairs.

We follow the verbal definition of the one-sided limit in part (i): a frequency is compatible
when the probability of observing at most the recorded count is **at least** 5%. The two-sided
Clopper–Pearson API splits its error budget in half, so its upper endpoint with budget `1 / 10`
has precisely this tail. The separate absence call uses a strict cutoff; a zero count whose
upper limit equals 5% is indeterminate. The call does not filter the observations in the index.
The study's reported association with branching time is empirical, not a property of the index.

Source: L. R. Yates et al., *Subclonal diversification of primary breast cancer revealed by
multiregion sequencing*, Nature Medicine 21 (2015), 751–759, Online Methods, “Measuring
heterogeneity in targeted capture data”, parts (i)–(iii), doi:10.1038/nm.3886.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.RegionalHeterogeneity

open Finset ProbabilityTheory MathlibExt.Probability.Statistics.ExactTests

/-- An observation at one gene in one sample: positive coverage and a variant count within it. -/
structure ReadCount where
  depth : ℕ
  variant : ℕ
  depth_pos : 0 < depth
  variant_le : variant ≤ depth

/-- Observed variant allele frequency, including zero when no variant reads were seen. -/
noncomputable def ReadCount.vaf (r : ReadCount) : ℝ := (r.variant : ℝ) / r.depth

lemma ReadCount.vaf_mem (r : ReadCount) : r.vaf ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < r.depth := by exact_mod_cast r.depth_pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) hn.le, (div_le_one hn).2 (by exact_mod_cast r.variant_le)⟩

/-- Among binomial success probabilities, the observed proportion maximizes the probability of
this count. This includes zero successes and all successes. -/
theorem ReadCount.likelihood_le (r : ReadCount) (p : unitInterval) :
    (binomial r.depth p).real {r.variant} ≤
      (binomial r.depth ⟨r.vaf, r.vaf_mem⟩).real {r.variant} := by
  open MathlibExt.Biology.CancerGenomics.DetectionPower in
    simp only [binomial_real_singleton]
    change binomPmf r.depth p r.variant ≤ binomPmf r.depth r.vaf r.variant
    rcases le_total (p : ℝ) r.vaf with h | h
    · exact binomPmf_le_binomPmf_of_le_div r.variant_le p.2.1 h le_rfl
    · exact binomPmf_le_binomPmf_of_div_le r.variant_le le_rfl h p.2.2

/-- The one-sided 95% upper limit for the binomial success probability. -/
noncomputable def ReadCount.upper95 (r : ReadCount) : ℝ :=
  clopperPearsonUpper r.depth r.variant (1 / 10)

/-- A frequency is at or below the upper limit exactly when its probability of producing at most
this many variant reads is at least 5%. In particular the equality case is compatible. -/
theorem ReadCount.le_upper95_iff (r : ReadCount) (p : unitInterval) :
    (p : ℝ) ≤ r.upper95 ↔ 1 / 20 ≤ (binomial r.depth p).real (Set.Iic r.variant) := by
  rw [binomial_real_Iic, ReadCount.upper95, le_clopperPearsonUpper_iff r.variant_le
    (by norm_num) (by norm_num) p.2]
  norm_num

/-- Under binomial sampling the upper limit covers the true frequency with probability at least
95%; discreteness does not in general give equality. -/
theorem upper95_coverage (n : ℕ) (p : unitInterval) :
    19 / 20 ≤ (binomial n p).real {x | (p : ℝ) ≤ clopperPearsonUpper n x (1 / 10)} := by
  convert clopperPearsonUpper_coverage (n := n) (p := p) HasLaw.id
    (α := 1 / 10) (by norm_num) (by norm_num) using 1 <;> norm_num

/-- Qualitative status of an observation, separate from the continuous index. -/
inductive MutationCall where
  | present | absent | indeterminate
  deriving DecidableEq

/-- Positive counts are present; zero counts are absent only for an upper limit strictly below
5%, and indeterminate otherwise. The threshold is on the unadjusted allele-frequency scale. -/
noncomputable def ReadCount.call (r : ReadCount) : MutationCall :=
  if r.variant = 0 then
    if r.upper95 < 1 / 20 then .absent else .indeterminate
  else .present

/-- At zero reads, the absence call is equivalent to the binomial probability of a zero count at
5% frequency being strictly below 5%. It therefore depends on coverage, not just on the count. -/
theorem ReadCount.call_absent_iff_of_zero (r : ReadCount) (hx : r.variant = 0) :
    r.call = .absent ↔ (19 / 20 : ℝ) ^ r.depth < 1 / 20 := by
  let p : unitInterval := ⟨1 / 20, by constructor <;> norm_num⟩
  have h := r.le_upper95_iff p
  have hset : Set.Iic (0 : ℕ) = {0} := by ext k; simp
  rw [hx, hset, binomial_real_zero] at h
  norm_num [p] at h
  simpa [ReadCount.call, hx] using not_congr h

/-- Observations of `g` genes in `b ≥ 2` samples of one tumor. Each sample has some variant reads,
so its estimated purity is positive. No equality of read depths is assumed. -/
structure Panel (g b : ℕ) where
  read : Fin g → Fin b → ReadCount
  two_samples : 2 ≤ b
  signal : ∀ j, ∃ i, 0 < (read i j).variant

variable {g b : ℕ}

/-- Sample-specific estimate of tumor cell fraction: the unweighted mean of the gene VAFs. -/
noncomputable def Panel.meanVAF (s : Panel g b) (j : Fin b) : ℝ :=
  (∑ i, (s.read i j).vaf) / g

lemma Panel.meanVAF_pos (s : Panel g b) (j : Fin b) : 0 < s.meanVAF j := by
  obtain ⟨i, hi⟩ := s.signal j
  have hg : 0 < g := i.pos
  have hv : 0 < (s.read i j).vaf :=
    div_pos (by exact_mod_cast hi) (by exact_mod_cast (s.read i j).depth_pos)
  exact div_pos (sum_pos' (fun k _ => ((s.read k j).vaf_mem).1) ⟨i, mem_univ i, hv⟩)
    (by exact_mod_cast hg)

/-- Purity-adjusted distance for one gene between two samples: point–point, upper–point, or
point–upper, whichever is smallest. There is no upper–upper term. -/
noncomputable def Panel.distance (s : Panel g b) (i : Fin g) (j k : Fin b) : ℝ :=
  let v := fun l => (s.read i l).vaf / s.meanVAF l
  let u := fun l => (s.read i l).upper95 / s.meanVAF l
  min |v j - v k| (min |u j - v k| |v j - u k|)

lemma Panel.distance_nonneg (s : Panel g b) (i : Fin g) (j k : Fin b) : 0 ≤ s.distance i j k :=
  le_min (abs_nonneg _) (le_min (abs_nonneg _) (abs_nonneg _))

/-- The two mixed comparisons exchange places when the samples are interchanged. -/
theorem Panel.distance_comm (s : Panel g b) (i : Fin g) (j k : Fin b) :
    s.distance i j k = s.distance i k j := by
  unfold Panel.distance
  dsimp only
  congr 1
  · exact abs_sub_comm _ _
  · rw [min_comm]
    congr 1 <;> exact abs_sub_comm _ _

/-- The heterogeneity index of Yates et al.: average over genes and unordered pairs of distinct
samples. For each gene and each `j`, the inner sum uses exactly the `k < j`; hence the divisor
is `g` times `b.choose 2`, i.e. `g b (b - 1) / 2`. -/
noncomputable def Panel.heterogeneityIndex (s : Panel g b) : ℝ :=
  (∑ i, ∑ j, ∑ k ∈ Iio j, s.distance i j k) / (g * (b.choose 2 : ℝ))

/-- The mean has a positive divisor: the panel has at least one gene and at least one distinct
sample pair. -/
lemma Panel.normalizer_pos (s : Panel g b) : 0 < (g : ℝ) * (b.choose 2 : ℝ) := by
  obtain ⟨i, _⟩ := s.signal ⟨0, lt_of_lt_of_le (by decide : 0 < 2) s.two_samples⟩
  exact mul_pos (by exact_mod_cast i.pos) (by exact_mod_cast Nat.choose_pos s.two_samples)

/-- The index is nonnegative. -/
theorem Panel.heterogeneityIndex_nonneg (s : Panel g b) : 0 ≤ s.heterogeneityIndex :=
  div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ =>
    s.distance_nonneg i j k) s.normalizer_pos.le

/-- Concordance implies zero heterogeneity: the adjusted point estimates for each gene agree
across samples. The upper limits (and therefore the coverages) need not agree. -/
theorem Panel.heterogeneityIndex_eq_zero_of_concordant (s : Panel g b)
    (h : ∀ i j k, (s.read i j).vaf / s.meanVAF j = (s.read i k).vaf / s.meanVAF k) :
    s.heterogeneityIndex = 0 := by
  have hd (i j k) : s.distance i j k = 0 := by
    refine le_antisymm ?_ (s.distance_nonneg i j k)
    calc s.distance i j k ≤ _ := min_le_left _ _
         _ = 0 := abs_eq_zero.mpr (sub_eq_zero.mpr (h i j k))
  simp [Panel.heterogeneityIndex, hd]

end Domains.Biology.CancerGenomics.RegionalHeterogeneity
