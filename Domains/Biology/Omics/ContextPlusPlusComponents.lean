/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Components of the context++ regression and isoform weighting

On one fixed transcript, capped site scores add on the log₂ scale. On a tandem 3′-UTR isoform
profile, sites need not occur on every molecule: the distal-to-proximal recurrence weights each
marginal effect by the remaining molecules that contain the site. Its inputs are retained,
nonoverlapping sites for one microRNA family; the fold neither selects nor sorts the sites.

The regression is parameterized by its fitted coefficients, feature encodings, and percentile
pairs. A scaled coordinate uses percentiles of that feature within that site type, measured after
any log₁₀ transform. In the context++ model the skewed coordinates include 3′-UTR and ORF lengths,
minimum distance to a 3′-UTR end, structural accessibility and 3′-UTR target-site abundance.
Already encoded categorical coordinates are not percentile-scaled.

Source: Vikram Agarwal, George W Bell, Jin-Wu Nam and David P Bartel, “Predicting effective
microRNA target sites in mammalian mRNAs”, *eLife* **4** (2015), e05005, doi:10.7554/eLife.05005.
See Tables 1 and 3 and Figure 4 for the regression, “Improvement over previous methods” for the
transcript sum, and “TargetScan7 predictions” for the isoform recurrence.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.ContextPlusPlusScore

open scoped NNReal
/-- The canonical site type is one of 8mer, 7mer-m8, 7mer-A1 and 6mer. -/
inductive SiteType where
  | eightMer | sevenMerM8 | sevenMerA1 | sixMer
  deriving DecidableEq

/-- The upper bound on the fitted log₂ fold change is −0.03 for 8mer, −0.02 for 7mer-m8,
−0.01 for 7mer-A1, and 0 for 6mer sites. -/
def SiteType.cap : SiteType → ℝ
  | .eightMer => -3 / 100
  | .sevenMerM8 => -2 / 100
  | .sevenMerA1 => -1 / 100
  | .sixMer => 0

/-- For every canonical site type `t`, `t.cap ≤ 0`. -/
theorem SiteType.cap_nonpos (t : SiteType) : t.cap ≤ 0 := by
  cases t <;> norm_num [cap]

/-- A percentile pair `(q05, q95)` of real numbers satisfying `q05 < q95`. It represents the
5th and 95th percentiles of a feature on the scale used by the regression. -/
structure Quantiles where
  /-- The lower endpoint `q05`: the 5th percentile on the chosen feature scale. -/
  q05 : ℝ
  /-- The upper endpoint `q95`: the 95th percentile on the same feature scale. -/
  q95 : ℝ
  /-- The endpoints satisfy `q05 < q95`, so `q95 − q05` is positive. -/
  increasing : q05 < q95

/-- For `q05 < q95` and real `x`, return `(x − q05) / (q95 − q05)`, with no clipping. -/
def Quantiles.scale (q : Quantiles) (x : ℝ) : ℝ := (x - q.q05) / (q.q95 - q.q05)

/-- For raw `x > 0` and log-scale percentiles `q05 < q95`, return
`(log₁₀(x) − q05) / (q95 − q05)` without clipping. -/
def Quantiles.scaleLog10 (q : Quantiles) (x : Set.Ioi (0 : ℝ)) : ℝ :=
  q.scale (Real.logb 10 x)

/-- A fit with `p` encoded coordinates consists of an intercept `β₀(t)` and slopes `β(t,ℓ)`
for each site type `t` and index `ℓ ∈ Fin p`. -/
structure Regression (p : ℕ) where
  /-- The intercept `β₀(t)` is the predicted log₂ fold change at encoded vector zero for type `t`
before capping. -/
  intercept : SiteType → ℝ
  /-- The real coefficient `β(t,ℓ)` multiplies encoded feature `ℓ` in the type-`t` fit. -/
  coefficient : SiteType → Fin p → ℝ

/-- For a regression `m`, site type `t` and encoded vector `x` of length `p`, the uncapped
log₂ score is `β₀(t) + ∑ ℓ, β(t,ℓ) · x(ℓ)`. -/
def Regression.rawScore {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ) : ℝ :=
  m.intercept t + dotProduct (m.coefficient t) x

/-- For any `p`-coordinate fit `m`, site type `t`, encoded real vectors `x, y`, and real `a`,
`rawScore(t, x + a·y) = rawScore(t, x) + a · ∑ ℓ, β(t,ℓ) · y(ℓ)`. -/
theorem Regression.rawScore_add_smul {p : ℕ} (m : Regression p) (t : SiteType)
    (x y : Fin p → ℝ) (a : ℝ) :
    m.rawScore t (x + a • y) = m.rawScore t x + a * dotProduct (m.coefficient t) y := by
  simp only [rawScore, dotProduct_add, dotProduct_smul, smul_eq_mul, add_assoc]

/-- The type of capped log₂ fold changes is the interval `{v : ℝ | v ≤ 0}`. -/
abbrev LogScore := Set.Iic (0 : ℝ)

/-- At site type `t` and encoded vector `x`, the capped log₂ score is
`min (β₀(t) + ∑ ℓ, β(t,ℓ) · x(ℓ)) (cap t)`. -/
def Regression.siteScore {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ) : LogScore :=
  ⟨min (m.rawScore t x) t.cap, (min_le_right ..).trans t.cap_nonpos⟩

/-- For every `p`-coordinate regression `m`, type `t` and encoded vector `x`,
`m.siteScore t x ≤ t.cap`. -/
theorem Regression.siteScore_le_cap {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ) :
    (m.siteScore t x : ℝ) ≤ t.cap := min_le_right ..

/-- For every `p`-coordinate regression `m`, type `t` and encoded vector `x`, if
`0 ≤ m.rawScore t x`, then `m.siteScore t x = t.cap`. -/
theorem Regression.siteScore_of_nonneg {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ)
    (h : 0 ≤ m.rawScore t x) : (m.siteScore t x : ℝ) = t.cap :=
  min_eq_right (t.cap_nonpos.trans h)

/-- For every `p`-coordinate regression `m`, type `t` and encoded vector `x`, if
`m.rawScore t x ≤ t.cap`, then `m.siteScore t x = m.rawScore t x`. -/
theorem Regression.siteScore_of_le_cap {p : ℕ} (m : Regression p) (t : SiteType) (x : Fin p → ℝ)
    (h : m.rawScore t x ≤ t.cap) : (m.siteScore t x : ℝ) = m.rawScore t x := min_eq_left h

/-- The preprocessing for one feature is either identity (an encoded coordinate), percentile
scaling on its original scale, or percentile scaling after a base-10 logarithm. Each scaled
coordinate carries a pair `q05(t) < q95(t)` for every site type `t`. -/
inductive FeatureScale where
  /-- An already encoded coordinate enters the regression as `x`. -/
  | encoded
  /-- Use `(x − q05(t)) / (q95(t) − q05(t))` for a real input `x`. -/
  | linear (quantiles : SiteType → Quantiles)
  /-- Use `(log₁₀(x) − q05(t)) / (q95(t) − q05(t))` for a positive raw input `x`. -/
  | log10 (quantiles : SiteType → Quantiles)

/-- The raw input for a log-transformed coordinate is a real `x > 0`. For an encoded or
linearly scaled coordinate, the input is any real `x`. -/
def FeatureScale.Input : FeatureScale → Type
  | .encoded | .linear _ => ℝ
  | .log10 _ => Set.Ioi (0 : ℝ)

/-- At site type `t`, return `x` for an encoded feature, `q(t).scale x` for a linear feature,
or `q(t).scale (log₁₀ x)` for a log feature with raw `x > 0`. Here `q.scale y` is
`(y − q05) / (q95 − q05)`, with no clipping. -/
def FeatureScale.normalize (f : FeatureScale) (t : SiteType) : f.Input → ℝ :=
  match f with
  | .encoded => fun x => x
  | .linear q => (q t).scale
  | .log10 q => (q t).scaleLog10

/-- For a site of type `t` with raw features `x`, return the capped log₂ fold change
`min (β₀(t) + ∑ ℓ, β(t,ℓ) · normalize(fℓ, t, xℓ)) (cap t)`. Each `fℓ` specifies identity,
linear scaling, or log₁₀ followed by scaling, with percentiles chosen for `t` and `ℓ`. -/
def Regression.scoreFromFeatures {p : ℕ} (m : Regression p) (features : Fin p → FeatureScale)
    (t : SiteType) (x : (ℓ : Fin p) → (features ℓ).Input) : LogScore :=
  m.siteScore t fun ℓ => (features ℓ).normalize t (x ℓ)

/-- For a finite set `H` of site identifiers and a nonpositive log₂ score `v(i)` for each,
the fixed-transcript total is `∑ i ∈ H, v(i)`. Equal scores at distinct sites count separately. -/
def transcriptScore {ι : Type*} (sites : Finset ι) (score : ι → LogScore) : ℝ :=
  ∑ i ∈ sites, (score i : ℝ)

/-- For any nonpositive site scores `v`, `transcriptScore ∅ v = 0`. -/
@[simp] theorem transcriptScore_empty {ι : Type*} (score : ι → LogScore) :
    transcriptScore ∅ score = 0 := Finset.sum_empty

/-- For any nonpositive site scores `v` and finite site sets `A ⊆ B`,
`transcriptScore B v ≤ transcriptScore A v`. -/
theorem transcriptScore_antitone {ι : Type*} (score : ι → LogScore) :
    Antitone (fun sites => transcriptScore sites score) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonpos h fun i _ _ => (score i).property

/-- For every finite site set `H` and nonpositive site scores `v`, `transcriptScore H v ≤ 0`. -/
theorem transcriptScore_nonpos {ι : Type*} (sites : Finset ι) (score : ι → LogScore) :
    transcriptScore sites score ≤ 0 := Finset.sum_nonpos fun i _ => (score i).property

/-- For site identifiers with decidable equality, disjoint finite sets `A, B` and nonpositive
site scores `v`, `transcriptScore (A ∪ B) v = transcriptScore A v + transcriptScore B v`. -/
theorem transcriptScore_union {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (score : ι → LogScore) : transcriptScore (s ∪ t) score =
      transcriptScore s score + transcriptScore t score := Finset.sum_union h

/-- For any finite site set `H` and nonpositive log₂ scores `v`, the identity
`log₂(∏ i ∈ H, 2 ^ v(i)) = transcriptScore H v` holds, including for the empty product. -/
theorem logb_prod_eq_transcriptScore {ι : Type*} (sites : Finset ι) (score : ι → LogScore) :
    Real.logb 2 (∏ i ∈ sites, (2 : ℝ) ^ (score i : ℝ)) = transcriptScore sites score := by
  rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), Real.logb_rpow (by norm_num)
    (by norm_num), transcriptScore]

/-- The affected isoform ratio is `affected / (affected + unaffected)` in `[0, 1]`, for
nonnegative abundances of molecules bearing and lacking a site with strictly positive total. -/
def affectedIsoformRatio (affected unaffected : ℝ≥0) (h : 0 < affected + unaffected) :
    unitInterval :=
  ⟨(affected : ℝ) / (affected + unaffected : ℝ), unitInterval.div_mem affected.coe_nonneg
    (show (0 : ℝ) < (affected : ℝ) + unaffected by exact_mod_cast h).le
    (le_add_of_nonneg_right unaffected.coe_nonneg)⟩

/-- A profile site is a pair `(v, a)` with capped log₂ score `v ≤ 0` and affected isoform
ratio `a ∈ [0, 1]`, for a retained, nonoverlapping site for one microRNA family. -/
structure ProfileSite where
  /-- The capped log₂ fold change `v ≤ 0` on a molecule bearing the site. -/
  score : LogScore
  /-- The affected isoform ratio `a ∈ [0, 1]`: the fraction of baseline abundance with the site. -/
  air : unitInterval

/-- For a site `s` with log₂ score `v ≤ 0`, the remaining-expression factor is `2 ^ v`. -/
def ProfileSite.factor (s : ProfileSite) : ℝ := (2 : ℝ) ^ (s.score : ℝ)

private theorem factor_pos (s : ProfileSite) : 0 < s.factor :=
  Real.rpow_pos_of_pos (by norm_num) _

private theorem factor_le_one (s : ProfileSite) : s.factor ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) s.score.property

/-- For a site with score `v` and affected isoform ratio `a`, update the depleted fraction `c`
to `c + (1 − 2 ^ v) · (a − c)`. -/
def ProfileSite.repress (s : ProfileSite) (c : ℝ) : ℝ :=
  c + (1 - s.factor) * ((s.air : ℝ) - c)

private theorem repress_affine (s : ProfileSite) (c : ℝ) :
    s.repress c = s.factor * c + (1 - s.factor) * s.air := by unfold ProfileSite.repress; ring

private theorem repress_mem (s : ProfileSite) {c : ℝ} (hc : c ∈ Set.Ico (0 : ℝ) 1) :
    s.repress c ∈ Set.Ico (0 : ℝ) 1 := by
  rw [repress_affine]
  have h := sub_nonneg.mpr (factor_le_one s)
  refine ⟨add_nonneg (mul_nonneg (factor_pos s).le hc.1)
    (mul_nonneg h (unitInterval.nonneg s.air)), ?_⟩
  linarith [mul_lt_mul_of_pos_left hc.2 (factor_pos s),
    mul_le_mul_of_nonneg_left (unitInterval.le_one s.air) h]

/-- Start at `C₀ = 0` and visit the list head first, from the most distal site to the most
proximal. At site `i` with score `vᵢ` and affected fraction `aᵢ`, set
`Cᵢ = Cᵢ₋₁ + (1 − 2 ^ vᵢ) · (aᵢ − Cᵢ₋₁)`; return `Cₙ`. The biological interpretation assumes
nested site-bearing populations on tandem 3′-UTR isoforms, not arbitrary overlaps. -/
def depletion (sites : List ProfileSite) : ℝ := sites.foldl (fun c s => s.repress c) 0

/-- For a distal-to-proximal list of `n` sites, the cumulative weighted log₂ score is
`log₂(1 − Cₙ)`, where `Cₙ = depletion sites` is the final depleted fraction. -/
def cumulativeWeightedScore (sites : List ProfileSite) : ℝ := Real.logb 2 (1 - depletion sites)

/-- For one site of score `v ≤ 0` and affected fraction `a ∈ [0, 1]`, the weighted score is
`log₂(1 − a · (1 − 2 ^ v))`. -/
def weightedSiteScore (s : ProfileSite) : ℝ := Real.logb 2 (1 - s.repress 0)

/-- For every profile site `s`, `cumulativeWeightedScore [s] = weightedSiteScore s`. -/
@[simp] theorem cumulativeWeightedScore_singleton (s : ProfileSite) :
    cumulativeWeightedScore [s] = weightedSiteScore s := rfl

/-- For the empty profile, `cumulativeWeightedScore [] = 0`. -/
@[simp] theorem cumulativeWeightedScore_nil : cumulativeWeightedScore [] = 0 := by
  simp [cumulativeWeightedScore, depletion]

/-- For every finite list of profile sites, `0 ≤ depletion sites < 1`; no order hypothesis
is needed for these bounds. -/
theorem depletion_mem (sites : List ProfileSite) : depletion sites ∈ Set.Ico (0 : ℝ) 1 := by
  induction sites using List.reverseRecOn with
  | nil => exact ⟨le_rfl, zero_lt_one⟩
  | append_singleton l s ih => simpa [depletion, List.foldl_append] using repress_mem s ih

/-- For every finite list of profile sites, `cumulativeWeightedScore sites ≤ 0`. -/
theorem cumulativeWeightedScore_nonpos (sites : List ProfileSite) :
    cumulativeWeightedScore sites ≤ 0 := by
  apply Real.logb_nonpos (by norm_num)
  · exact sub_nonneg.mpr (depletion_mem sites).2.le
  · exact sub_le_self _ (depletion_mem sites).1

/-- For every nonpositive score `v`, the weighted score at affected fraction zero is
`weightedSiteScore ⟨v, 0⟩ = 0`. -/
@[simp] theorem weightedSiteScore_zero_air (v : LogScore) : weightedSiteScore ⟨v, 0⟩ = 0 := by
  simp [weightedSiteScore, ProfileSite.repress]

/-- For every nonpositive score `v`, the weighted score at affected fraction one is
`weightedSiteScore ⟨v, 1⟩ = v`. -/
@[simp] theorem weightedSiteScore_one_air (v : LogScore) : weightedSiteScore ⟨v, 1⟩ = v := by
  simp [weightedSiteScore, ProfileSite.repress, ProfileSite.factor, Real.logb_rpow]

/-- If lists `xs` and `ys` have the same length and each corresponding pair `(s,t)` has
`s.score = t.score` and `s.air ≤ t.air`, then
`cumulativeWeightedScore ys ≤ cumulativeWeightedScore xs`.
The pairing respects list order; no monotonicity within either list is required. -/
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

/-- For fixed `v ≤ 0` and affected fractions `0 ≤ a ≤ b ≤ 1`,
`weightedSiteScore ⟨v, b⟩ ≤ weightedSiteScore ⟨v, a⟩`. -/
theorem weightedSiteScore_antitone_air (v : LogScore) :
    Antitone (fun a : unitInterval => weightedSiteScore ⟨v, a⟩) := by
  intro a b h
  exact cumulativeWeightedScore_antitone_air (xs := [⟨v, a⟩]) (ys := [⟨v, b⟩]) (.cons ⟨rfl, h⟩ .nil)

private theorem repress_le_of_le (s : ProfileSite) {c a : ℝ} (hc : c ≤ a) (ha : s.air ≤ a) :
    s.repress c ≤ a := by
  rw [repress_affine]
  linarith [mul_le_mul_of_nonneg_left hc (factor_pos s).le,
    mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (factor_le_one s))]

/-- If `xs` is an order-preserving sublist of `ys` and the affected fractions in `ys` are
pairwise nondecreasing from head to tail, then
`cumulativeWeightedScore ys ≤ cumulativeWeightedScore xs`.
For tandem isoforms the nondecreasing order is distal to proximal. -/
theorem cumulativeWeightedScore_le_of_sublist {xs ys : List ProfileSite} (h : xs.Sublist ys)
    (order : ys.Pairwise (fun s t => s.air ≤ t.air)) :
    cumulativeWeightedScore ys ≤ cumulativeWeightedScore xs := by
  suffices aux : ∀ {c d : ℝ}, c ≤ d → (∀ s ∈ ys, d ≤ s.air) →
      xs.foldl (fun z s => s.repress z) c ≤ ys.foldl (fun z s => s.repress z) d by
    exact Real.logb_le_logb_of_le (by norm_num) (sub_pos.mpr (depletion_mem ys).2)
      (sub_le_sub_left (aux (le_refl 0) fun s _ => unitInterval.nonneg s.air) 1)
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

/-- For a finite list of sites and `a ∈ [0, 1]`, if every site in the list has affected
fraction `a`, then `1 − depletion sites = (1 − a) + a · 2 ^ (∑ᵢ vᵢ)`, with `vᵢ` the site scores.
The sum is over list positions, including repeated entries. -/
theorem remaining_eq_of_constant_air (sites : List ProfileSite) (a : unitInterval)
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

/-- If every site in a finite list has affected fraction one, then its cumulative weighted
score is the sum of its log₂ site scores: `cumulativeWeightedScore sites = ∑ᵢ vᵢ` over the list. -/
theorem cumulativeWeightedScore_of_full_air (sites : List ProfileSite)
    (h : ∀ s ∈ sites, s.air = 1) :
    cumulativeWeightedScore sites = (sites.map (fun s => (s.score : ℝ))).sum := by
  rw [cumulativeWeightedScore, remaining_eq_of_constant_air sites 1 h]
  simp [Real.logb_rpow]

/-- For any profile site with score `v ≤ 0` and affected fraction `a ∈ [0,1]`,
`weightedSiteScore s = log₂((1 − a) + a · 2 ^ v)`. -/
theorem weightedSiteScore_eq_logb_mix (s : ProfileSite) :
    weightedSiteScore s = Real.logb 2 ((1 - (s.air : ℝ)) + s.air * s.factor) := by
  unfold weightedSiteScore ProfileSite.repress
  congr 1
  ring

/-- For each profile site `s` with `s.score ≤ 0` and `s.air ∈ [0, 1]`,
`s.score ≤ weightedSiteScore s ≤ 0`. -/
theorem weightedSiteScore_mem (s : ProfileSite) :
    weightedSiteScore s ∈ Set.Icc (s.score : ℝ) 0 := by
  obtain ⟨v, a⟩ := s
  constructor
  · simpa using weightedSiteScore_antitone_air v (show a ≤ 1 from unitInterval.le_one a)
  · simpa using weightedSiteScore_antitone_air v (show 0 ≤ a from unitInterval.nonneg a)

end Domains.Biology.Omics.ContextPlusPlusScore
