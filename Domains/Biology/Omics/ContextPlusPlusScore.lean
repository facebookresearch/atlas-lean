/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Context++ scores for canonical microRNA sites

A site-type-specific affine predictor of log₂ fold change is capped *before* combining sites.
For a single transcript the capped log scores add. For an isoform profile they generally do not:
the marginal effect of each site acts only on the remaining molecules that contain it.

The regression takes already encoded features and fitted coefficients, not sequences. Categorical
coordinates can be indicator variables; for a continuous feature use `Quantiles.scale` after
its prescribed transformation (for a log₁₀ feature, `Real.logb 10` on positive input). No
truncation to the unit interval is part of the quantile scaling.

## Reference

Vikram Agarwal, George W Bell, Jin-Wu Nam and David P Bartel, “Predicting effective microRNA
target sites in mammalian mRNAs”, *eLife* **4** (2015), e05005.
<https://doi.org/10.7554/eLife.05005>. See Figure 4 and Tables 1 and 3; “Improvement over
previous methods” for the single-transcript sum; “Stepwise regression and multiple linear
regression models” and “TargetScan7 predictions” for the caps and the isoform recurrence.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.ContextPlusPlusScore

open scoped NNReal
/-- The four canonical site classes for which separate regressions were fitted. -/
inductive SiteType where
  | eightMer | sevenMerM8 | sevenMerA1 | sixMer
  deriving DecidableEq

/-- Upper bound on the predicted log₂ fold change, in order of site type. -/
def SiteType.cap : SiteType → ℝ
  | .eightMer => -3 / 100
  | .sevenMerM8 => -2 / 100
  | .sevenMerA1 => -1 / 100
  | .sixMer => 0

/-- Each of the four caps is nonpositive. -/
theorem SiteType.cap_nonpos (t : SiteType) : t.cap ≤ 0 := by
  cases t <;> norm_num [cap]

/-- Type-specific 5th and 95th percentiles of one transformed continuous feature. -/
structure Quantiles where
  /-- Fifth percentile of the transformed values for this site type. -/
  q05 : ℝ
  /-- Ninety-fifth percentile of the same reference distribution. -/
  q95 : ℝ
  /-- A positive reference range is required for this normalization. -/
  increasing : q05 < q95

/-- Trimmed min-max normalization, without clipping values outside the percentile interval. -/
def Quantiles.scale (q : Quantiles) (x : ℝ) : ℝ := (x - q.q05) / (q.q95 - q.q05)

/-- Normalize a positive, log₁₀-transformed feature using percentiles in log₁₀ units. -/
def Quantiles.scaleLog10 (q : Quantiles) (x : Set.Ioi (0 : ℝ)) : ℝ :=
  q.scale (Real.logb 10 x)

/-- Coefficients for encoded feature vectors of dimension `p`, with one fit per site type. -/
structure Regression (p : ℕ) where
  /-- Baseline predicted log₂ fold change for each canonical site type. -/
  intercept : SiteType → ℝ
  /-- Fitted slope for each encoded feature within a site type. -/
  coefficient : SiteType → Fin p → ℝ

/-- Uncapped fitted log₂ fold change for a site with scaled features `x`. -/
def Regression.rawScore {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ) : ℝ :=
  m.intercept t + dotProduct (m.coefficient t) x

/-- Increments of the raw fit are linear; the intercept is counted just once. -/
theorem Regression.rawScore_add_smul {p : ℕ} (m : Regression p) (t : SiteType)
    (x y : Fin p → ℝ) (a : ℝ) :
    m.rawScore t (x + a • y) = m.rawScore t x + a * dotProduct (m.coefficient t) y := by
  simp only [rawScore, dotProduct_add, dotProduct_smul, smul_eq_mul, add_assoc]

/-- A finished site score is a nonpositive log₂ fold change. -/
abbrev LogScore := Set.Iic (0 : ℝ)

/-- Predicted log₂ fold change at a canonical site after applying its site-type cap. -/
def Regression.siteScore {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ) : LogScore :=
  ⟨min (m.rawScore t x) t.cap, (min_le_right ..).trans t.cap_nonpos⟩

/-- The reported score cannot exceed the cap, even if the raw fit is positive. -/
theorem Regression.siteScore_le_cap {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ) :
    (m.siteScore t x : ℝ) ≤ t.cap := min_le_right ..

/-- A nonnegative raw prediction saturates at the type-specific cap, not always at zero. -/
theorem Regression.siteScore_of_nonneg {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ)
    (h : 0 ≤ m.rawScore t x) : (m.siteScore t x : ℝ) = t.cap :=
  min_eq_right (t.cap_nonpos.trans h)

/-- A fit below the cap passes through unchanged. -/
theorem Regression.siteScore_of_le_cap {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ)
    (h : m.rawScore t x ≤ t.cap) : (m.siteScore t x : ℝ) = m.rawScore t x := min_eq_left h

/-- Total log₂ effect on one fixed transcript. Distinct site identifiers may have equal scores. -/
def transcriptScore {ι : Type*} (sites : Finset ι) (score : ι → LogScore) : ℝ :=
  ∑ i ∈ sites, (score i : ℝ)

/-- A transcript with no sites has no predicted change. -/
@[simp] theorem transcriptScore_empty {ι : Type*} (score : ι → LogScore) :
    transcriptScore ∅ score = 0 := Finset.sum_empty

/-- Adding sites to a fixed transcript cannot increase its predicted log fold change. -/
theorem transcriptScore_antitone {ι : Type*} (score : ι → LogScore) :
    Antitone (fun sites => transcriptScore sites score) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonpos h fun i _ _ => (score i).property

/-- The fixed-transcript log₂ fold change is nonpositive, including for an empty site set. -/
theorem transcriptScore_nonpos {ι : Type*} (sites : Finset ι) (score : ι → LogScore) :
    transcriptScore sites score ≤ 0 := Finset.sum_nonpos fun i _ => (score i).property

/-- Disjoint sets of sites contribute additively on a fixed transcript. -/
theorem transcriptScore_union {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (score : ι → LogScore) : transcriptScore (s ∪ t) score =
      transcriptScore s score + transcriptScore t score := Finset.sum_union h

/-- Multiplication of independent remaining-expression factors gives the same log₂ total. -/
theorem logb_prod_eq_transcriptScore {ι : Type*} (sites : Finset ι) (score : ι → LogScore) :
    Real.logb 2 (∏ i ∈ sites, (2 : ℝ) ^ (score i : ℝ)) = transcriptScore sites score := by
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), Real.logb_rpow (by norm_num)
    (by norm_num), transcriptScore]

/-- Fraction of the isoform abundance bearing a site. -/
abbrev AIR := Set.Icc (0 : ℝ) 1

/-- AIR from the total abundances of isoforms containing and lacking the site, respectively.
An empty profile does not define a ratio. -/
def affectedIsoformRatio (affected unaffected : ℝ≥0) (h : 0 < affected + unaffected) : AIR :=
  ⟨(affected : ℝ) / (affected + unaffected : ℝ), by positivity, by
    have hp : (0 : ℝ) < (affected : ℝ) + unaffected := by exact_mod_cast h
    exact (div_le_one hp).2 (le_add_of_nonneg_right unaffected.coe_nonneg)⟩

/-- A retained, nonoverlapping site for one miRNA family, carrying its capped score and AIR. -/
structure ProfileSite where
  /-- Capped single-site log₂ fold change on a molecule containing the site. -/
  score : LogScore
  /-- Proportion of the baseline isoform population containing the site. -/
  air : AIR

/-- The expression factor on molecules bearing the site, before weighting by isoform abundance. -/
def ProfileSite.factor (s : ProfileSite) : ℝ := (2 : ℝ) ^ (s.score : ℝ)

private theorem factor_pos (s : ProfileSite) : 0 < s.factor :=
  Real.rpow_pos_of_pos (by norm_num) _

private theorem factor_le_one (s : ProfileSite) : s.factor ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) s.score.property

/-- Update the fraction already depleted (`c`) with the marginal repression of this site. -/
def ProfileSite.repress (s : ProfileSite) (c : ℝ) : ℝ :=
  c + (1 - s.factor) * ((s.air : ℝ) - c)

private theorem repress_affine (s : ProfileSite) (c : ℝ) :
    s.repress c = s.factor * c + (1 - s.factor) * s.air := by unfold ProfileSite.repress; ring

private theorem repress_mem (s : ProfileSite) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    s.repress c ∈ Set.Ico (0 : ℝ) 1 := by
  rw [repress_affine]
  have h := sub_nonneg.mpr (factor_le_one s)
  refine ⟨add_nonneg (mul_nonneg (factor_pos s).le hc.1) (mul_nonneg h s.air.property.1), ?_⟩
  linarith [mul_lt_mul_of_pos_left hc.2 (factor_pos s),
    mul_le_mul_of_nonneg_left s.air.property.2 h]

/-- Predicted depleted fraction after processing sites on tandem 3'-UTR isoforms from distal to
proximal, starting at zero; this biological interpretation assumes nested site-bearing isoform
populations rather than arbitrary overlapping isoforms. -/
def depletion (sites : List ProfileSite) : ℝ := sites.foldl (fun c s => s.repress c) 0

/-- TargetScan7 cumulative weighted context++ score of an ordered tandem 3'-UTR isoform profile
processed from distal to proximal. -/
def cumulativeWeightedScore (sites : List ProfileSite) : ℝ := Real.logb 2 (1 - depletion sites)

/-- Weighted score of an isolated site: the unaffected fraction retains all of its expression. -/
def weightedSiteScore (s : ProfileSite) : ℝ := Real.logb 2 (1 - s.repress 0)

/-- With one site the cumulative score agrees with the individually weighted score. -/
@[simp] theorem cumulativeWeightedScore_singleton (s : ProfileSite) :
    cumulativeWeightedScore [s] = weightedSiteScore s := rfl

/-- An empty profile predicts no log fold change. -/
@[simp] theorem cumulativeWeightedScore_nil : cumulativeWeightedScore [] = 0 := by
  simp [cumulativeWeightedScore, depletion]

/-- For any finite profile some expression remains; in particular the logarithm is well-defined. -/
theorem depletion_mem (sites : List ProfileSite) : depletion sites ∈ Set.Ico (0 : ℝ) 1 := by
  induction sites using List.reverseRecOn with
  | nil => exact ⟨le_rfl, zero_lt_one⟩
  | append_singleton l s ih => simpa [depletion, List.foldl_append] using repress_mem s ih

/-- The profile score is a nonpositive log₂ fold change. -/
theorem cumulativeWeightedScore_nonpos (sites : List ProfileSite) :
    cumulativeWeightedScore sites ≤ 0 := by
  apply Real.logb_nonpos (by norm_num)
  · exact sub_nonneg.mpr (depletion_mem sites).2.le
  · exact sub_le_self _ (depletion_mem sites).1

/-- With no molecules bearing a site, the site contributes no log fold change. -/
@[simp] theorem weightedSiteScore_zero_air (v : LogScore) : weightedSiteScore ⟨v, 0⟩ = 0 := by
  simp [weightedSiteScore, ProfileSite.repress]

/-- A site on all molecules has its original capped score. -/
@[simp] theorem weightedSiteScore_one_air (v : LogScore) : weightedSiteScore ⟨v, 1⟩ = v := by
  simp [weightedSiteScore, ProfileSite.repress, ProfileSite.factor, Real.logb_rpow]

/-- Increasing AIR at any or all corresponding sites (holding their scores fixed) cannot
increase the predicted log fold change. Both lists use distal-to-proximal order. -/
theorem cumulativeWeightedScore_antitone_air {xs ys : List ProfileSite}
    (h : List.Forall₂ (fun s t : ProfileSite => s.score = t.score ∧ s.air ≤ t.air) xs ys) :
    cumulativeWeightedScore ys ≤ cumulativeWeightedScore xs := by
  suffices aux : ∀ {c d : ℝ}, c ≤ d → xs.foldl (fun z s => s.repress z) c ≤
      ys.foldl (fun z s => s.repress z) d by
    exact Real.logb_le_logb_of_le (by norm_num) (sub_pos.mpr (depletion_mem ys).2)
      (sub_le_sub_left (aux (le_refl 0)) 1)
  induction h with
  | nil => exact fun hcd => hcd
  | @cons s t xs ys hst _ ih =>
    intro c d hcd
    apply ih
    change s.repress c ≤ t.repress d
    have hf : s.factor = t.factor := congrArg (fun v : LogScore => (2 : ℝ) ^ (v : ℝ)) hst.1
    rw [repress_affine, repress_affine, hf]
    exact add_le_add (mul_le_mul_of_nonneg_left hcd (factor_pos t).le)
      (mul_le_mul_of_nonneg_left hst.2 (sub_nonneg.mpr (factor_le_one t)))

/-- Increasing the fraction that bears an isolated site cannot weaken its predicted repression. -/
theorem weightedSiteScore_antitone_air (v : LogScore) :
    Antitone (fun a : AIR => weightedSiteScore ⟨v, a⟩) := by
  intro a b h
  exact cumulativeWeightedScore_antitone_air (xs := [⟨v, a⟩]) (ys := [⟨v, b⟩]) (.cons ⟨rfl, h⟩ .nil)

private theorem repress_le_of_le (s : ProfileSite) {c a : ℝ} (hc : c ≤ a) (ha : s.air ≤ a) :
    s.repress c ≤ a := by
  rw [repress_affine]
  linarith [mul_le_mul_of_nonneg_left hc (factor_pos s).le,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (factor_le_one s))]

/-- Adding sites in their physical order cannot increase CWCS. For tandem isoforms AIR is
nondecreasing from distal to proximal: every molecule reaching a distal site reaches the
more proximal sites. The smaller list is an order-preserving selection, not merely shorter. -/
theorem cumulativeWeightedScore_le_of_sublist {xs ys : List ProfileSite} (h : xs.Sublist ys)
    (order : ys.Pairwise (fun s t => s.air ≤ t.air)) :
    cumulativeWeightedScore ys ≤ cumulativeWeightedScore xs := by
  suffices aux : ∀ {c d : ℝ}, c ≤ d → (∀ s ∈ ys, d ≤ s.air) →
      xs.foldl (fun z s => s.repress z) c ≤ ys.foldl (fun z s => s.repress z) d by
    exact Real.logb_le_logb_of_le (by norm_num) (sub_pos.mpr (depletion_mem ys).2)
      (sub_le_sub_left (aux (le_refl 0) fun s _ => s.air.property.1) 1)
  induction h with
  | slnil => exact fun hcd _ => hcd
  | cons s h ih =>
    intro c d hcd hd
    obtain ⟨hs, ht⟩ := List.pairwise_cons.mp order
    apply ih ht
    · exact hcd.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (factor_le_one s))
        (sub_nonneg.mpr (hd s List.mem_cons_self))))
    · exact fun t hmem => repress_le_of_le s (hd t (List.mem_cons_of_mem _ hmem)) (hs t hmem)
  | cons_cons s h ih =>
    intro c d hcd hd
    obtain ⟨hs, ht⟩ := List.pairwise_cons.mp order
    apply ih ht
    · change s.repress c ≤ s.repress d
      rw [repress_affine, repress_affine]
      gcongr
      exact (factor_pos s).le
    · exact fun t hmem => repress_le_of_le s (hd t (List.mem_cons_of_mem _ hmem)) (hs t hmem)

/-- Under the tandem 3'-UTR nesting assumption, sites with equal affected fraction `a` occur on the
same affected isoform population (up to zero-abundance isoforms): unaffected molecules retain
expression `1`, affected molecules multiply all site factors, and processing order drops out. -/
theorem remaining_eq_of_constant_air (sites : List ProfileSite) (a : AIR)
    (h : ∀ s ∈ sites, s.air = a) :
    1 - depletion sites = 1 - (a : ℝ) + a * (2 : ℝ) ^ (sites.map (fun s => (s.score : ℝ))).sum := by
  induction sites using List.reverseRecOn with
  | nil => simp [depletion]
  | append_singleton l s ih =>
    have hs : s.air = a := h s (by simp)
    have hl := ih (fun t ht => h t (List.mem_append_left _ ht))
    simp only [depletion, List.foldl_append, List.foldl_cons, List.foldl_nil] at hl ⊢
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [repress_affine, hs, ProfileSite.factor]
    linear_combination (2 : ℝ) ^ (s.score : ℝ) * hl

/-- When all sites are present on every isoform the ordered CWCS reduces to the unweighted
sum of the capped site scores, as for a single fixed transcript. -/
theorem cumulativeWeightedScore_of_full_air (sites : List ProfileSite)
    (h : ∀ s ∈ sites, s.air = 1) :
    cumulativeWeightedScore sites = (sites.map (fun s => (s.score : ℝ))).sum := by
  rw [cumulativeWeightedScore, remaining_eq_of_constant_air sites 1 h]
  simp [Real.logb_rpow]

/-- The single-site score on the expression scale is an arithmetic mixture, not a geometric one. -/
theorem weightedSiteScore_eq_logb_mix (s : ProfileSite) :
    weightedSiteScore s = Real.logb 2 ((1 - (s.air : ℝ)) + s.air * s.factor) := by
  unfold weightedSiteScore ProfileSite.repress
  congr 1
  ring

/-- An increase in the abundance of unaffected isoforms attenuates the single-site prediction:
the weighted log score lies between the capped site score and zero. -/
theorem weightedSiteScore_mem (s : ProfileSite) :
    weightedSiteScore s ∈ Set.Icc (s.score : ℝ) 0 := by
  obtain ⟨v, a⟩ := s
  constructor
  · simpa using weightedSiteScore_antitone_air v (show a ≤ 1 from a.property.2)
  · simpa using weightedSiteScore_antitone_air v (show 0 ≤ a from a.property.1)

end Domains.Biology.Omics.ContextPlusPlusScore
