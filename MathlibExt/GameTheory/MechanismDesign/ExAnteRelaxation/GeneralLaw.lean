/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.Auction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The single-agent ex ante bound for general nonnegative value laws

A bidder's value has an arbitrary law `μ` on `[0, ∞)`: atoms, unbounded support and gaps are
allowed, and no finite mean is assumed. A single-parameter mechanism `(Q, P)` is incentive
compatible on the type space `[0, ∞)` (`∀ b, IsIncentiveCompatibleOn Q P 0 b`), allocates with
probability `Q t ∈ [0, 1]`, gives the zero type a nonnegative utility, and has an integrable
payment. Let `R` be concave on `[0, 1]` and lie above every *feasible posted price*: whenever
the price `c ≥ 0` is accepted with probability `μ [c, ∞) ≥ q`, `c q ≤ R q` (for the raw revenue
curve `q ↦ q sup {v | q ≤ μ [v, ∞)}` this is the definition of the supremum). Then

`∫ P dμ ≤ R (∫ Q dμ)`   (`integral_payment_le_of_concave_general`).

## Proof

Incentive compatibility and the zero type's utility bound the payment by the envelope
`P t ≤ P* t = t Q t - ∫_0^t Q`. Writing `Q t = |{u ∈ (0, 1] : u < Q t}|`, the level sets
`{t | u < Q t}` are upper intervals (`[c u, ∞)` or `(c u, ∞)`, possibly empty) with cutoff
`c u`, and `P* t = ∫_0^1 c u · 1[u < Q t] du`. By Tonelli (all integrands nonnegative, so no
finite mean is needed) the envelope revenue is `∫_0^1 c u · q u du`, where `q u` is the
probability of the `u`-level set. That set is contained in `[c u, ∞)`, so `c u q u ≤ R (q u)`;
a supergradient of `R` at `q = ∫ q u du = ∫ Q dμ` integrates this to `R q` (at `q = 0` and
`q = 1`, where `R` may have no supergradient, `q u` is almost surely constant).

The cutoff is the infimum of `{s ≥ 0 | u < Q s}`, taken in `ℝ≥0∞` so that it is monotone in `u`
(an empty level set has cutoff `⊤`) and hence measurable.
-/

namespace MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign.SingleParameter

/-! ### Cutoffs of a monotone allocation -/

section Cutoff

variable {Qt : ℝ → ℝ}

/-- The extended cutoff of the `u`-level set: `inf {s ≥ 0 | u < Qt s}` in `ℝ≥0∞`. -/
noncomputable def cutoffE (Qt : ℝ → ℝ) (u : ℝ) : ENNReal :=
  ⨅ s ∈ {s : ℝ | 0 ≤ s ∧ u < Qt s}, ENNReal.ofReal s

/-- The real cutoff: `cutoffE Qt u` as a real number, which is `0` when the nonnegative level
set `{s ≥ 0 | u < Qt s}` is empty (extended cutoff `⊤`). -/
noncomputable def cutoff (Qt : ℝ → ℝ) (u : ℝ) : ℝ := (cutoffE Qt u).toReal

theorem monotone_cutoffE : Monotone (cutoffE Qt) := by
  intro u u' huu'
  unfold cutoffE
  exact iInf₂_mono' fun s hs => ⟨s, ⟨hs.1, lt_of_le_of_lt huu' hs.2⟩, le_rfl⟩

theorem measurable_cutoff : Measurable (cutoff Qt) :=
  ENNReal.measurable_toReal.comp monotone_cutoffE.measurable

theorem cutoff_nonneg (u : ℝ) : 0 ≤ cutoff Qt u := ENNReal.toReal_nonneg

theorem cutoffE_le {u s : ℝ} (hs : 0 ≤ s) (hus : u < Qt s) : cutoffE Qt u ≤ ENNReal.ofReal s :=
  iInf₂_le s ⟨hs, hus⟩

theorem cutoffE_ne_top {u s : ℝ} (hs : 0 ≤ s) (hus : u < Qt s) : cutoffE Qt u ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cutoffE_le hs hus)

/-- The real cutoff is a lower bound of the nonnegative level set: `cutoff Qt u ≤ s` whenever
`0 ≤ s` and `u < Qt s`. -/
theorem cutoff_le {u s : ℝ} (hs : 0 ≤ s) (hus : u < Qt s) : cutoff Qt u ≤ s :=
  ENNReal.toReal_le_of_le_ofReal hs (cutoffE_le hs hus)

/-- **Points of a nonempty level set below any bound above its cutoff.** If the nonnegative
level set `{s ≥ 0 | u < Qt s}` is nonempty (`cutoffE Qt u ≠ ⊤`), then for every `s` strictly
above its cutoff there is a point `s'` of that set with `s' < s`. The hypothesis is needed: for
the constant allocation `1 / 2` and the level `3 / 4` the level set is empty, the real cutoff is
`0`, and `s = 1` lies above it. -/
theorem exists_lt_of_cutoff_lt {u s : ℝ} (hne : cutoffE Qt u ≠ ⊤) (hs : cutoff Qt u < s) :
    ∃ s', 0 ≤ s' ∧ u < Qt s' ∧ s' < s := by
  have h1 : cutoffE Qt u < ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_toReal hne]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (cutoff_nonneg u) hs)).2 hs
  unfold cutoffE at h1
  simp only [iInf_lt_iff] at h1
  obtain ⟨s', ⟨hs'0, hs'u⟩, hlt⟩ := h1
  exact ⟨s', hs'0, hs'u, (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1⟩

variable (hQm : Monotone Qt)
include hQm

/-- **Level sets in `(0, t]`.** For a nondecreasing allocation `Qt` and `t ≥ 0`, the
intersection of the level set `{s | u < Qt s}` with `(0, t]` has length `t - cutoff Qt u` when
`u < Qt t`, and has length zero otherwise. Monotonicity is needed: for `Qt` equal to `1` on
`(0, 1)` and `0` elsewhere, `u = 1 / 2` and `t = 2`, the intersection has length `1` although
`u < Qt t` fails. -/
theorem volume_real_levelSet_inter_Ioc {t u : ℝ} (ht : 0 ≤ t) :
    volume.real ({s | u < Qt s} ∩ Ioc 0 t) = if u < Qt t then t - cutoff Qt u else 0 := by
  split_ifs with hut
  · have hne := cutoffE_ne_top ht hut
    set c := cutoff Qt u
    have hc0 : 0 ≤ c := cutoff_nonneg u
    have hct : c ≤ t := cutoff_le ht hut
    have hsub : Ioc c t ⊆ {s | u < Qt s} ∩ Ioc 0 t := by
      intro s hs
      obtain ⟨s', _, hs'u, hs's⟩ := exists_lt_of_cutoff_lt hne hs.1
      exact ⟨lt_of_lt_of_le hs'u (hQm hs's.le), lt_of_le_of_lt hc0 hs.1, hs.2⟩
    have hdiff : ({s | u < Qt s} ∩ Ioc 0 t) \ Ioc c t ⊆ {c} := by
      intro s hs
      have hcs : c ≤ s := cutoff_le hs.1.2.1.le hs.1.1
      have : ¬ c < s := fun h => hs.2 ⟨h, hs.1.2.2⟩
      exact le_antisymm (not_lt.1 this) hcs
    have hae : ({s | u < Qt s} ∩ Ioc 0 t) =ᵐ[volume] Ioc c t := by
      refine ae_eq_set.2 ⟨measure_mono_null hdiff (Real.volume_singleton), ?_⟩
      rw [sdiff_eq_empty.2 hsub, measure_empty]
    rw [measureReal_congr hae, Real.volume_real_Ioc_of_le hct]
  · have : {s | u < Qt s} ∩ Ioc 0 t = ∅ := by
      ext s
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      intro hus _ hst
      exact hut (lt_of_lt_of_le hus (hQm hst))
    rw [this, measureReal_empty]

omit hQm in
/-- The probability measure on `(0, 1]` used for levels. -/
private theorem volume_real_Iio_inter_Ioc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    volume.real (Iio x ∩ Ioc (0 : ℝ) 1) = x := by
  have hset : Iio x ∩ Ioc (0 : ℝ) 1 = Ioo 0 x := by
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hx.2⟩
  rw [hset, Real.volume_real_Ioo_of_le hx.1, sub_zero]

omit hQm in
/-- **Layer cake for one allocation probability.** For `x ∈ [0, 1]`,
`x = ∫_{u ∈ (0, 1]} 1[u < x] du`. -/
theorem integral_levels_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ u in Ioc (0 : ℝ) 1, (if u < x then (1 : ℝ) else 0) = x := by
  have : (fun u : ℝ => if u < x then (1 : ℝ) else 0) = (Iio x).indicator fun _ => 1 := by
    funext u; simp [Set.indicator, mem_Iio]
  rw [this, integral_indicator_const _ measurableSet_Iio,
    measureReal_restrict_apply measurableSet_Iio, volume_real_Iio_inter_Ioc hx]
  simp

/-- **The payment envelope as a mixture of cutoffs.** For a monotone allocation with values in
`[0, 1]` and `t ≥ 0`, `t Qt t - ∫_0^t Qt = ∫_{u ∈ (0, 1]} c u · 1[u < Qt t] du`. -/
theorem envelope_eq_integral_cutoff (hQ01 : ∀ t, Qt t ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    t * Qt t - ∫ s in (0 : ℝ)..t, Qt s =
      ∫ u in Ioc (0 : ℝ) 1, (if u < Qt t then cutoff Qt u else 0) := by
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  set lam : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t) with hlam
  set E : Set (ℝ × ℝ) := {p | p.2 < Qt p.1} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_snd (hQm.measurable.comp measurable_fst)
  have hEi : Integrable (E.indicator fun _ => (1 : ℝ)) (lam.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hEm
  -- `∫_0^t Qt` as an integral over levels
  have h1 : ∫ s in (0 : ℝ)..t, Qt s = ∫ u, volume.real ({s | u < Qt s} ∩ Ioc 0 t) ∂ν := by
    rw [intervalIntegral.integral_of_le ht]
    have hs : ∀ s, Qt s = ∫ u, E.indicator (fun _ => (1 : ℝ)) (s, u) ∂ν := by
      intro s
      rw [← integral_levels_eq (hQ01 s)]
      exact integral_congr_ae (ae_of_all _ fun u => by simp [hE, Set.indicator])
    rw [integral_congr_ae (ae_of_all _ hs),
      integral_integral_swap (f := fun s u => E.indicator (fun _ => (1 : ℝ)) (s, u)) hEi]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have : (fun s => E.indicator (fun _ => (1 : ℝ)) (s, u)) = {s | u < Qt s}.indicator 1 := by
      funext s; simp [hE, Set.indicator]
    simp only [this]
    rw [integral_indicator_one (measurableSet_lt measurable_const hQm.measurable), hlam,
      measureReal_restrict_apply (measurableSet_lt measurable_const hQm.measurable)]
  have h2 : t * Qt t = ∫ u, (if u < Qt t then t else 0) ∂ν := by
    have e : ∀ u : ℝ, (if u < Qt t then t else 0) = t * (if u < Qt t then (1 : ℝ) else 0) :=
      fun u => by split_ifs <;> simp
    rw [integral_congr_ae (ae_of_all _ e), integral_const_mul, integral_levels_eq (hQ01 t)]
  have hlev : ∀ u, volume.real ({s | u < Qt s} ∩ Ioc 0 t) =
      if u < Qt t then t - cutoff Qt u else 0 := fun u => volume_real_levelSet_inter_Ioc hQm ht
  simp_rw [hlev] at h1
  rw [h1, h2, ← integral_sub]
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only; split_ifs <;> ring
  · exact ((integrable_const t).indicator (measurableSet_Iio (a := Qt t))).congr
      (ae_of_all _ fun u => by simp [Set.indicator, mem_Iio])
  · refine Integrable.of_bound (C := t) ?_ (ae_of_all _ fun u => ?_)
    · exact ((measurable_const.sub measurable_cutoff).ite measurableSet_Iio
        measurable_const).aestronglyMeasurable
    · split_ifs with hut
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [cutoff_nonneg (Qt := Qt) u, cutoff_le ht hut]
      · simp [ht]

end Cutoff

/-! ### The single-agent bound -/

/-- **Single-agent ex ante bound for a general nonnegative law.** Let `μ` be a probability
law on `ℝ` with `μ (Iio 0) = 0`. Let `(Q, P)` be incentive compatible on `[0, ∞)`, with
`Q t ∈ [0, 1]` for `t ≥ 0`, `U 0 ≥ 0` and `P` integrable. If `R` is concave on `[0, 1]` and
`c q ≤ R q` whenever `c ≥ 0`, `q ∈ [0, 1]` and `q ≤ μ.real (Ici c)`, then
`∫ P dμ ≤ R (∫ Q dμ)`. -/
theorem integral_payment_le_of_concave_general {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) {Q P : ℝ → ℝ} (hIC : ∀ b, IsIncentiveCompatibleOn Q P 0 b)
    (hQ : ∀ t, 0 ≤ t → Q t ∈ Icc (0 : ℝ) 1) (hU : 0 ≤ truthfulUtility Q P 0)
    (hP : Integrable P μ) {R : ℝ → ℝ} (hR : ConcaveOn ℝ (Icc 0 1) R)
    (hRmaj : ∀ c, 0 ≤ c → ∀ q ∈ Icc (0 : ℝ) 1, q ≤ μ.real (Ici c) → c * q ≤ R q) :
    ∫ t, P t ∂μ ≤ R (∫ t, Q t ∂μ) := by
  -- the monotone extension of `Q` to the whole line
  set Qt : ℝ → ℝ := fun t => Q (max t 0) with hQt
  have hQmono : MonotoneOn Q (Ici 0) := fun s hs t ht hst =>
    (hIC (max s t)).allocation_monotoneOn ⟨hs, le_max_left _ _⟩ ⟨ht, le_max_right _ _⟩ hst
  have hQm : Monotone Qt := fun s t hst =>
    hQmono (show (0 : ℝ) ≤ max s 0 from le_max_right _ _) (le_max_right _ _)
      (max_le_max_right 0 hst)
  have hQt01 : ∀ t, Qt t ∈ Icc (0 : ℝ) 1 := fun t => hQ _ (le_max_right _ _)
  have hQeq : ∀ t, 0 ≤ t → Q t = Qt t := fun t ht => by simp [hQt, max_eq_left ht]
  have hpos : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h0
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  have hν1 : ν.real univ = 1 := by
    rw [hν, measureReal_restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_real_Ioc_of_le zero_le_one, sub_zero]
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]; simp⟩
  -- level probabilities
  set qf : ℝ → ℝ := fun u => μ.real {t | u < Qt t} with hqf
  have hlevm : ∀ u, MeasurableSet {t | u < Qt t} := fun u =>
    measurableSet_lt measurable_const hQm.measurable
  have hqf01 : ∀ u, qf u ∈ Icc (0 : ℝ) 1 := fun u => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hqfm : Measurable qf := by
    have : Antitone qf := fun u u' huu' => measureReal_mono fun t ht =>
      lt_of_le_of_lt huu' ht
    exact this.measurable
  have hqfi : Integrable qf ν :=
    Integrable.of_bound (C := 1) hqfm.aestronglyMeasurable (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hqf01 u).1, (hqf01 u).2])
  -- the ex ante sale probability is the integral of the level probabilities
  set E : Set (ℝ × ℝ) := {p | p.2 < Qt p.1} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_snd (hQm.measurable.comp measurable_fst)
  have hq : ∫ t, Q t ∂μ = ∫ u, qf u ∂ν := by
    have hQae : (fun t => Q t) =ᵐ[μ] Qt := by
      filter_upwards [hpos] with t ht using hQeq t ht
    rw [integral_congr_ae hQae]
    have hs : ∀ t, Qt t = ∫ u, E.indicator (fun _ => (1 : ℝ)) (t, u) ∂ν := by
      intro t
      rw [← integral_levels_eq (hQt01 t)]
      exact integral_congr_ae (ae_of_all _ fun u => by simp [hE, Set.indicator])
    rw [integral_congr_ae (ae_of_all _ hs),
      integral_integral_swap (f := fun t u => E.indicator (fun _ => (1 : ℝ)) (t, u))
      ((integrable_const (1 : ℝ)).indicator hEm)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have : (fun t => E.indicator (fun _ => (1 : ℝ)) (t, u)) = {t | u < Qt t}.indicator 1 := by
      funext t; simp [hE, Set.indicator]
    simp only [this]
    rw [integral_indicator_one (hlevm u)]
  set q := ∫ t, Q t ∂μ with hqdef
  -- the cutoff revenue of each level is below the curve
  have hcq : ∀ u, cutoff Qt u * qf u ≤ R (qf u) := by
    intro u
    refine hRmaj _ (cutoff_nonneg u) _ (hqf01 u) ?_
    by_cases hne : cutoffE Qt u = ⊤
    · -- an empty level set: no type above level `u`
      have hempty : {t | u < Qt t} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        by_contra h
        push Not at h
        exact cutoffE_ne_top (le_max_right t 0) (show u < Qt (max t 0) by
          simpa [hQt] using h) hne
      simp only [hqf, hempty, measureReal_empty]
      exact measureReal_nonneg
    · have hsub : {t | u < Qt t} ⊆ Ici (cutoff Qt u) ∪ Iio 0 := by
        intro t ht
        by_cases ht0 : 0 ≤ t
        · exact Or.inl (cutoff_le ht0 ht)
        · exact Or.inr (not_le.1 ht0)
      calc qf u ≤ μ.real (Ici (cutoff Qt u) ∪ Iio 0) := measureReal_mono hsub
        _ ≤ μ.real (Ici (cutoff Qt u)) + μ.real (Iio 0) := measureReal_union_le _ _
        _ = μ.real (Ici (cutoff Qt u)) := by
          have : μ.real (Iio 0) = 0 := by simp [measureReal_def, h0]
          rw [this, add_zero]
  -- the envelope payment
  set Pst : ℝ → ℝ := fun t => t * Qt t - ∫ s in (0 : ℝ)..t, Qt s with hPst
  have hQtii : ∀ x y, IntervalIntegrable Qt volume x y := fun x y => hQm.intervalIntegrable
  have hPstm : Measurable Pst :=
    (measurable_id.mul hQm.measurable).sub
      (intervalIntegral.continuous_primitive hQtii 0).measurable
  have hPle : ∀ᵐ t ∂μ, P t ≤ Pst t := by
    filter_upwards [hpos] with t ht
    have hpay := (hIC t).payment_formula ⟨ht, le_rfl⟩
    have hint : ∫ s in (0 : ℝ)..t, Q s = ∫ s in (0 : ℝ)..t, Qt s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht] at hs; exact hQeq s hs.1
    simp only [hPst]
    rw [hint, hQeq t ht] at hpay
    linarith
  set G : ℝ → ℝ → ℝ := fun t u => if u < Qt t then cutoff Qt u else 0 with hG
  have hPstG : ∀ t, 0 ≤ t → Pst t = ∫ u, G t u ∂ν := fun t ht =>
    envelope_eq_integral_cutoff hQm hQt01 ht
  have hG0 : ∀ t u, 0 ≤ G t u := fun t u => by
    simp only [hG]; split_ifs
    · exact cutoff_nonneg u
    · exact le_rfl
  have hGm : Measurable (Function.uncurry G) :=
    (measurable_cutoff.comp measurable_snd).ite hEm measurable_const
  -- Tonelli: the envelope revenue is `∫ c u q u du`
  have hlint : ∫⁻ t, ENNReal.ofReal (Pst t) ∂μ =
      ∫⁻ u, ENNReal.ofReal (cutoff Qt u * qf u) ∂ν := by
    have step1 : ∫⁻ t, ENNReal.ofReal (Pst t) ∂μ = ∫⁻ t, ∫⁻ u, ENNReal.ofReal (G t u) ∂ν ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hpos] with t ht
      rw [hPstG t ht]
      refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun u => hG0 t u)
      refine Integrable.of_bound (C := t) (hGm.comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun u => ?_)
      simp only [hG]
      split_ifs with hut
      · rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg u)]; exact cutoff_le ht hut
      · simp [ht]
    rw [step1, lintegral_lintegral_swap (show Measurable (Function.uncurry fun t u =>
      ENNReal.ofReal (G t u)) from ENNReal.measurable_ofReal.comp hGm).aemeasurable]
    refine lintegral_congr fun u => ?_
    have : (fun t => ENNReal.ofReal (G t u)) =
        {t | u < Qt t}.indicator fun _ => ENNReal.ofReal (cutoff Qt u) := by
      funext t; simp only [hG, Set.indicator, mem_ofPred_eq]; split_ifs <;> simp
    rw [this, lintegral_indicator_const (hlevm u), ENNReal.ofReal_mul (cutoff_nonneg u)]
    congr 1
    rw [hqf, ofReal_measureReal (measure_ne_top _ _)]
  -- an integrable majorant `B` of the cutoff revenues with `∫ B ≤ R q`
  have hB : ∃ B : ℝ → ℝ, Integrable B ν ∧ ∫ u, B u ∂ν ≤ R q ∧
      ∀ᵐ u ∂ν, cutoff Qt u * qf u ≤ B u := by
    have hqrange : q ∈ Icc (0 : ℝ) 1 := by
      rw [hq]
      refine ⟨integral_nonneg fun u => (hqf01 u).1, ?_⟩
      calc ∫ u, qf u ∂ν ≤ ∫ _u, (1 : ℝ) ∂ν :=
            integral_mono hqfi (integrable_const 1) fun u => (hqf01 u).2
        _ = 1 := by simp
    rcases eq_or_lt_of_le hqrange.1 with hq0 | hq0
    · -- `q = 0`: almost every level probability vanishes
      refine ⟨fun _ => R 0, integrable_const _, by rw [← hq0]; simp, ?_⟩
      have hzero : qf =ᵐ[ν] 0 := by
        have := (integral_eq_zero_iff_of_nonneg (fun u => (hqf01 u).1) hqfi).1
          (by rw [← hq, ← hq0])
        exact this
      filter_upwards [hzero] with u hu
      simp only [Pi.zero_apply] at hu
      rw [hu, mul_zero]
      simpa using hRmaj 0 le_rfl 0 ⟨le_rfl, zero_le_one⟩ measureReal_nonneg
    rcases eq_or_lt_of_le hqrange.2 with hq1 | hq1
    · -- `q = 1`: almost every level probability is one
      refine ⟨fun _ => R 1, integrable_const _, by simp [hq1], ?_⟩
      have hone : (fun u => 1 - qf u) =ᵐ[ν] 0 := by
        refine (integral_eq_zero_iff_of_nonneg (fun u => sub_nonneg.2 (hqf01 u).2)
          ((integrable_const 1).sub hqfi)).1 ?_
        rw [integral_sub (integrable_const 1) hqfi, ← hq, hq1]; simp
      filter_upwards [hone] with u hu
      simp only [Pi.zero_apply, sub_eq_zero] at hu
      have := hcq u
      rw [← hu] at this ⊢
      exact this
    · -- interior `q`: a supergradient
      obtain ⟨l, hl⟩ := hR.exists_le_add_mul ⟨hq0, hq1⟩
      refine ⟨fun u => R q + l * (qf u - q), (integrable_const _).add
        ((hqfi.sub (integrable_const _)).const_mul l), ?_, ae_of_all _ fun u =>
          (hcq u).trans (hl _ (hqf01 u))⟩
      have e1 : ∫ u, (R q + l * (qf u - q)) ∂ν = ∫ _u, R q ∂ν + ∫ u, l * (qf u - q) ∂ν :=
        integral_add (integrable_const _) ((hqfi.sub (integrable_const _)).const_mul l)
      have e2 : ∫ u, l * (qf u - q) ∂ν = l * (∫ u, qf u ∂ν - ∫ _u, q ∂ν) := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub hqfi (integrable_const _)
      change ∫ u, (R q + l * (qf u - q)) ∂ν ≤ R q
      rw [e1, e2, ← hq]
      simp
  obtain ⟨B, hBi, hBint, hBle⟩ := hB
  have hRq : 0 ≤ R q := by
    have hqrange : q ∈ Icc (0 : ℝ) 1 := by
      refine ⟨integral_nonneg_of_ae (by filter_upwards [hpos] with t ht using (hQ t ht).1), ?_⟩
      calc q ≤ ∫ _t, (1 : ℝ) ∂μ := integral_mono_ae (hQt01 0 |> fun _ => by
              refine Integrable.of_bound (C := 1) ?_ ?_
              · exact (hQm.measurable.aestronglyMeasurable).congr
                  (by filter_upwards [hpos] with t ht using (hQeq t ht).symm)
              · filter_upwards [hpos] with t ht
                rw [Real.norm_eq_abs, abs_le]
                constructor <;> linarith [(hQ t ht).1, (hQ t ht).2])
            (integrable_const 1) (by filter_upwards [hpos] with t ht using (hQ t ht).2)
        _ = 1 := by simp
    have h00 : μ.real (Iio 0) = 0 := by simp [measureReal_def, h0]
    have := hRmaj 0 le_rfl q hqrange (by
      rw [show Ici (0 : ℝ) = (Iio 0)ᶜ by ext; simp, measureReal_compl measurableSet_Iio, h00]
      simp [hqrange.2])
    simpa using this
  -- assemble
  have hBnn : 0 ≤ᵐ[ν] B := by
    filter_upwards [hBle] with u hu
    exact (mul_nonneg (cutoff_nonneg u) (hqf01 u).1).trans hu
  have hlint_le : ∫⁻ t, ENNReal.ofReal (Pst t) ∂μ ≤ ENNReal.ofReal (R q) := by
    rw [hlint]
    calc ∫⁻ u, ENNReal.ofReal (cutoff Qt u * qf u) ∂ν ≤ ∫⁻ u, ENNReal.ofReal (B u) ∂ν :=
          lintegral_mono_ae (by filter_upwards [hBle] with u hu using ENNReal.ofReal_le_ofReal hu)
      _ = ENNReal.ofReal (∫ u, B u ∂ν) := (ofReal_integral_eq_lintegral_ofReal hBi hBnn).symm
      _ ≤ ENNReal.ofReal (R q) := ENNReal.ofReal_le_ofReal hBint
  have hPstnn : 0 ≤ᵐ[μ] Pst := by
    filter_upwards [hpos] with t ht
    rw [hPstG t ht]
    exact integral_nonneg fun u => hG0 t u
  have hPsti : Integrable Pst μ := by
    refine ⟨hPstm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hPstnn]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  calc ∫ t, P t ∂μ ≤ ∫ t, Pst t ∂μ := integral_mono_ae hP hPsti hPle
    _ = (∫⁻ t, ENNReal.ofReal (Pst t) ∂μ).toReal := integral_eq_lintegral_of_nonneg_ae hPstnn
        hPstm.aestronglyMeasurable
    _ ≤ R q := ENNReal.toReal_le_of_le_ofReal hRq hlint_le

end MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation
