/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.FactSixTwo
public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.C1Base
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.NearOptimality
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.Lemma20

/-! # The preprocessing chord: (C1) and the virtual bound for the dilated buyer

In the preprocessing of Algorithm 1 (Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763) a buyer with
revenue curve `r` and virtual value CDF `D` becomes a buyer with `D*(x) = D((1 + ε) x)` on
`(1, u*]`. `FactSixTwo.dilateCurve r c u a = tailor (q ↦ min (r q / c) (u q)) a` realizes it as an
actual curve; here the tailoring quantile is the cutoff `a = virtualQuantile r c`, the probability
`Pr[Φ ≥ c]` that the virtual value is at least `c = 1 + ε`. With this cutoff:

* `one_le_rightSlope_dilateCurve`: **(C1)** for the dilated buyer: `1 ≤ ∂₊r*(w)` on `(0, a)`;
* `dilateCurve_le_cutoff`: `a` is a maximizer of `r*`, so `(0, a)` is the whole (C1) range;
* `virtualLaw_dilateCurve_real_Iio_le`: **the one-sided virtual bound**
  `D*(x) ≤ D(c x)` for `x ∈ [1, u]`;
* `preprocessing_loss_le_of_le`: with this bound the loss of the preprocessing in the virtual
  objective is at most `5 ε` (from `preprocessing_loss_le`), for the actual dilated instance in
  `preprocessing_loss_dilateCurve`.

The exact equality `D* = D(c ·)` on `(1, u*]` is not needed and not claimed.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open RevenueCurveLaw AnonymousPricingConstant

/-! ### Right slopes and virtual quantiles -/

/-- The right derivative of a minimum is at least the minimum of the right derivatives. -/
theorem min_le_hasDerivWithinAt_min {f g : ℝ → ℝ} {w f' g' m : ℝ}
    (hf : HasDerivWithinAt f f' (Ioi w) w) (hg : HasDerivWithinAt g g' (Ioi w) w)
    (hm : HasDerivWithinAt (fun q => min (f q) (g q)) m (Ioi w) w) : min f' g' ≤ m := by
  have hw : w ∉ Ioi w := lt_irrefl w
  rw [hasDerivWithinAt_iff_tendsto_slope' hw] at hf hg hm
  refine le_of_tendsto_of_tendsto (hf.min hg) hm ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : w < y)
  simp only [slope_def_field]
  have hyw : 0 < y - w := by linarith
  rw [min_div_div_right hyw.le]
  apply div_le_div_of_nonneg_right _ hyw.le
  have := min_le_left (f y - f w) (g y - g w)
  have := min_le_right (f y - f w) (g y - g w)
  have := min_le_left (f w) (g w)
  have := min_le_right (f w) (g w)
  rcases min_choice (f y) (g y) with h | h <;> rw [h] <;> linarith

variable {r : ℝ → ℝ} {c u : ℝ}

/-- For a curve `r` concave on `[0, 1]` and an interior quantile `w ∈ (0, 1)` with `w <
virtualQuantile r x`, the right slope satisfies `x ≤ rightSlope r w`. -/
theorem le_rightSlope_of_lt_virtualQuantile (hr : ConcaveOn ℝ (Icc 0 1) r) {x w : ℝ}
    (hw : w ∈ Ioo (0 : ℝ) 1) (hwa : w < virtualQuantile r x) : x ≤ rightSlope r w := by
  obtain ⟨w', hw'mem, hww'⟩ := exists_lt_of_lt_csSup (insert_nonempty 0 (virtualSet r x)) hwa
  rcases hw'mem with rfl | hw'
  · exact absurd hww' (not_lt.2 hw.1.le)
  · exact hw'.2.trans (antitoneOn_rightSlope hr hw hw'.1 hww'.le)

/-- A quantile with right slope at least `x` lies below the virtual quantile at `x`. -/
theorem le_virtualQuantile_of_le_rightSlope {x w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1)
    (h : x ≤ rightSlope r w) : w ≤ virtualQuantile r x :=
  le_csSup (bddAbove_insert_virtualSet x) (mem_insert_of_mem _ ⟨hw, h⟩)

/-! ### The capped curve -/

/-- The dilated curve before tailoring: `r / c` with prices capped at `u`. -/
noncomputable def capCurve (r : ℝ → ℝ) (c u : ℝ) (q : ℝ) : ℝ := min (r q / c) (u * q)

theorem concaveOn_div_const (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) :
    ConcaveOn ℝ (Icc 0 1) (fun q => r q / c) :=
  (hr.smul (inv_nonneg.2 hc.le)).congr fun q _ => by simp [div_eq_inv_mul]

/-- For `c > 0` and a curve `r` concave on `[0, 1]`, the capped scaled curve `capCurve r c u` is
concave on `[0, 1]`. -/
theorem concaveOn_capCurve (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) :
    ConcaveOn ℝ (Icc 0 1) (capCurve r c u) := by
  have h2 : ConcaveOn ℝ (Icc 0 1) (fun q : ℝ => u * q) :=
    ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ => by simp only [smul_eq_mul]; apply le_of_eq; ring⟩
  exact (concaveOn_div_const hc hr).inf h2

/-- For a curve `r` continuous on `[0, 1]`, the capped scaled curve `capCurve r c u` is
continuous on `[0, 1]`. -/
theorem continuousOn_capCurve (hcr : ContinuousOn r (Icc 0 1)) :
    ContinuousOn (capCurve r c u) (Icc 0 1) :=
  ContinuousOn.inf (hcr.div_const c) (continuousOn_const.mul continuousOn_id)

/-- For `c > 0`, `r(1) ≥ 0` and `u ≥ 0`, `capCurve r c u 1 ≥ 0`. -/
theorem capCurve_one_nonneg (hc : 0 < c) (hr1 : 0 ≤ r 1) (hu : 0 ≤ u) : 0 ≤ capCurve r c u 1 :=
  le_min (div_nonneg hr1 hc.le) (by simpa using hu)

/-- For `c > 0`, `r` concave on `[0, 1]` with `r(1) ≥ 0`, `u ≥ 0`, `a < 1`, and `q ∈ [0, a]`,
`dilateCurve r c u a q = capCurve r c u q`. -/
theorem dilateCurve_eq_capCurve (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (hr1 : 0 ≤ r 1)
    (hu : 0 ≤ u) {a q : ℝ} (ha1 : a < 1) (hq0 : 0 ≤ q) (hqa : q ≤ a) :
    dilateCurve r c u a q = capCurve r c u q :=
  tailor_eq_of_le (concaveOn_capCurve hc hr) (capCurve_one_nonneg hc hr1 hu) ha1 hq0 hqa

/-- For `c > 0`, `r` concave and continuous on `[0, 1]`, `u ≥ 1`, and positive cutoff `a =
virtualQuantile r c > 0`, `q ↦ capCurve r c u q - q` is monotone on `[0, a]`. -/
theorem monotoneOn_capCurve_sub_id (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hcr : ContinuousOn r (Icc 0 1)) (hu : 1 ≤ u) (ha0 : 0 < virtualQuantile r c) :
    MonotoneOn (fun q => capCurve r c u q - q) (Icc 0 (virtualQuantile r c)) := by
  set a := virtualQuantile r c
  have hdiv := monotoneOn_sub_id_of_C1 (concaveOn_div_const hc hr) (hcr.div_const c)
    ⟨ha0, virtualQuantile_le_one c⟩ fun w hw => by
      have hw1 : w < 1 := hw.2.trans_le (virtualQuantile_le_one c)
      rw [rightSlope_div, le_div_iff₀ hc, one_mul]
      exact le_rightSlope_of_lt_virtualQuantile hr ⟨hw.1, hw1⟩ hw.2
  intro x hx y hy hxy
  have h1 := hdiv hx hy hxy
  have h2 : u * x - x ≤ u * y - y := by nlinarith
  simp only [capCurve] at h1 ⊢
  rw [← min_sub_sub_right, ← min_sub_sub_right]
  exact min_le_min h1 h2

/-! ### (C1) and the maximizer for the dilated buyer -/

/-- **(C1) for the dilated buyer.** For `c > 0`, `r` concave and continuous on `[0, 1]` with
`r(1) ≥ 0`, `u ≥ 1`, cutoff `a = virtualQuantile r c < 1`, and any `w ∈ (0, a)`, `1 ≤ rightSlope
(dilateCurve r c u a) w`. -/
theorem one_le_rightSlope_dilateCurve (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hcr : ContinuousOn r (Icc 0 1)) (hr1 : 0 ≤ r 1) (hu : 1 ≤ u)
    (ha1 : virtualQuantile r c < 1) {w : ℝ} (hw : w ∈ Ioo 0 (virtualQuantile r c)) :
    1 ≤ rightSlope (dilateCurve r c u (virtualQuantile r c)) w := by
  set a := virtualQuantile r c
  have ha0 : 0 < a := hw.1.trans hw.2
  have hw1 : w < 1 := hw.2.trans ha1
  have hcap := concaveOn_capCurve (u := u) hc hr
  change 1 ≤ rightSlope (tailor (capCurve r c u) a) w
  rw [rightSlope_tailor_of_lt hcap (capCurve_one_nonneg hc hr1 (by linarith)) ha1 hw.1 hw.2]
  have hd := SingleItemPricing.hasDerivWithinAt_rightSlope
    (hcap.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) ⟨hw.1, hw1⟩
  have hs := hcap.slope_le_of_hasDerivWithinAt_Ioi ⟨hw.1.le, hw1.le⟩ ⟨ha0.le, ha1.le⟩ hw.2 hd
  have hm := monotoneOn_capCurve_sub_id hc hr hcr hu ha0 ⟨hw.1.le, hw.2.le⟩
    ⟨ha0.le, le_rfl⟩ hw.2.le
  simp only at hm
  have : 1 ≤ slope (capCurve r c u) w a := by
    rw [slope_def_field, le_div_iff₀ (by linarith [hw.2])]; linarith
  exact this.trans hs

/-- **The cutoff maximizes the dilated curve.** For `c > 0`, `r` concave and continuous on `[0,
1]` with `r(0) ≥ 0`, `r(1) ≥ 0`, `u ≥ 1`, cutoff `a = virtualQuantile r c < 1`, and every `x ∈
[0, 1]`, `dilateCurve r c u a x ≤ dilateCurve r c u a a`. -/
theorem dilateCurve_le_cutoff (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hcr : ContinuousOn r (Icc 0 1)) (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) (hu : 1 ≤ u)
    (ha1 : virtualQuantile r c < 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dilateCurve r c u (virtualQuantile r c) x ≤
      dilateCurve r c u (virtualQuantile r c) (virtualQuantile r c) := by
  set a := virtualQuantile r c
  have ha0 : 0 ≤ a := virtualQuantile_nonneg c
  have hu0 : 0 ≤ u := by linarith
  have hcap := concaveOn_capCurve (u := u) hc hr
  have hcap1 := capCurve_one_nonneg hc hr1 hu0
  rw [dilateCurve_eq_capCurve hc hr hr1 hu0 ha1 ha0 le_rfl]
  have hcapa : 0 ≤ capCurve r c u a := by
    have hz : 0 ≤ capCurve r c u 0 := le_min (div_nonneg hr0 hc.le) (by simp)
    have hch : 0 ≤ chord (capCurve r c u) 0 a := by
      simpa [chord] using mul_nonneg hz (sub_nonneg.mpr ha1.le)
    exact hch.trans (chord_le hcap hcap1 le_rfl zero_lt_one ha0 ha1.le)
  rcases le_or_gt x a with hxa | hax
  · rw [dilateCurve_eq_capCurve hc hr hr1 hu0 ha1 hx.1 hxa]
    rcases eq_or_lt_of_le ha0 with ha | ha
    · have hx0 : x = 0 := le_antisymm (ha ▸ hxa) hx.1
      rw [hx0, ← ha]
    · have := monotoneOn_capCurve_sub_id hc hr hcr hu ha ⟨hx.1, hxa⟩ ⟨ha0, le_rfl⟩ hxa
      simp only at this
      linarith
  · change tailor (capCurve r c u) a x ≤ capCurve r c u a
    unfold tailor chord
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hx.2]

/-! ### The one-sided virtual bound -/

/-- **One-sided virtual-CDF bound for the dilated buyer.** For `c > 0`, `r` concave on `[0, 1]`
with `r(1) ≥ 0`, cutoff `a = virtualQuantile r c < 1`, and `x ∈ [1, u]`, the virtual left CDF
`(virtualLaw (dilateCurve r c u a)).real (Iio x)` is at most `(virtualLaw r).real (Iio (c *
x))`. -/
theorem virtualLaw_dilateCurve_real_Iio_le (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hr1 : 0 ≤ r 1) (ha1 : virtualQuantile r c < 1) {x : ℝ} (hx : x ∈ Icc 1 u) :
    (virtualLaw (dilateCurve r c u (virtualQuantile r c))).real (Iio x) ≤
      (virtualLaw r).real (Iio (c * x)) := by
  set a := virtualQuantile r c
  have hu0 : 0 ≤ u := by linarith [hx.1, hx.2]
  have hcap := concaveOn_capCurve (u := u) hc hr
  have hcap1 := capCurve_one_nonneg hc hr1 hu0
  have hdil : ConcaveOn ℝ (Icc 0 1) (dilateCurve r c u a) := concaveOn_dilateCurve hc hr
  rw [virtualLaw_real_Iio hdil, virtualLaw_real_Iio hr]
  -- below the cutoff, a slope `≥ c x` of `r` gives a slope `≥ x` of `r*`
  have hbelow : ∀ w ∈ Ioo (0 : ℝ) 1, w < a → c * x ≤ rightSlope r w →
      w ≤ virtualQuantile (dilateCurve r c u a) x := by
    intro w hw hwa hcx
    refine le_virtualQuantile_of_le_rightSlope hw ?_
    change x ≤ rightSlope (tailor (capCurve r c u) a) w
    rw [rightSlope_tailor_of_lt hcap hcap1 ha1 hw.1 hwa]
    have hf : HasDerivWithinAt (fun q => r q / c) (rightSlope r w / c) (Ioi w) w :=
      (SingleItemPricing.hasDerivWithinAt_rightSlope
        (hr.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) hw).div_const c
    have hg : HasDerivWithinAt (fun q : ℝ => u * q) u (Ioi w) w := by
      have := ((hasDerivAt_id w).const_mul u).hasDerivWithinAt (s := Ioi w)
      simpa using this
    have hm := min_le_hasDerivWithinAt_min hf hg
      (SingleItemPricing.hasDerivWithinAt_rightSlope
        (hcap.subset Ioc_subset_Icc_self (convex_Ioc 0 1)) hw)
    have : x ≤ rightSlope r w / c := by rw [le_div_iff₀ hc, mul_comm]; exact hcx
    exact le_trans (le_min this hx.2) hm
  have hcx1 : c ≤ c * x := by nlinarith [hx.1]
  have hq0 := virtualQuantile_nonneg (r := dilateCurve r c u a) x
  refine sub_le_sub_left (csSup_le (insert_nonempty _ _) ?_) 1
  rintro w (rfl | ⟨hw, hcx⟩)
  · exact hq0
  have hwa : w ≤ a := le_virtualQuantile_of_le_rightSlope hw (hcx1.trans hcx)
  rcases lt_or_eq_of_le hwa with hwa | hwe
  · exact hbelow w hw hwa hcx
  · -- `w = a`: every quantile below `a` qualifies; pass to the supremum
    rw [hwe] at hw hcx ⊢
    by_contra hlt
    push Not at hlt
    set m := max (virtualQuantile (dilateCurve r c u a) x) 0
    have hm : m < a := max_lt hlt hw.1
    have hw' : (m + a) / 2 ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [le_max_right (virtualQuantile (dilateCurve r c u a) x) 0],
        by linarith [hw.2]⟩
    have hlt' : (m + a) / 2 < a := by linarith
    have := hbelow _ hw' hlt'
      (hcx.trans (antitoneOn_rightSlope hr hw' hw hlt'.le))
    linarith [le_max_left (virtualQuantile (dilateCurve r c u a) x) 0]

/-! ### Near-optimality of the preprocessing -/

/-- **Preprocessing loss for any family below the dilated CDFs.** Let `0 < ε < 1` and for each
`i ∈ s` let `D i, Ds i : ℝ → ℝ` be monotone `[0, 1]`-valued functions satisfying `Ds i x ≤ D i
((1 + ε) * x)` on `(1, Rinv ε]`, with integrable tails `1 - D i` on `(2, ∞)` and `(Rinv ε, ∞)`
whose respective integrals are bounded above by `a i` and nonnegative `b i`, with
`∑ i ∈ s, log (1 + a i) ≤ R 2` and `∑ i ∈ s, log (1 + b i) ≤ ε`. The bound at `2` implies
`0 ≤ a i` for each `i ∈ s`. Then `(∫ x in Ioi 1, (1 - ∏ i ∈ s, D i x)) -
∫ x in Ioc 1 (Rinv ε), (1 - ∏ i ∈ s, Ds i x) ≤ 5 * ε`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.1, Algorithm 1, and §5.2,
near-optimality (Lemmas 14–15); this one-sided comparison form is derived here from
`preprocessing_loss_le`. -/
theorem preprocessing_loss_le_of_le {ι : Type*} (s : Finset ι) {D Ds : ι → ℝ → ℝ} {a b : ι → ℝ}
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hD : ∀ i ∈ s, ∀ y, D i y ∈ Icc (0 : ℝ) 1)
    (hmono : ∀ i ∈ s, Monotone (D i)) (hDs : ∀ i ∈ s, ∀ y, Ds i y ∈ Icc (0 : ℝ) 1)
    (hmonos : ∀ i ∈ s, Monotone (Ds i))
    (hle : ∀ i ∈ s, ∀ x ∈ Ioc 1 (Rinv ε), Ds i x ≤ D i ((1 + ε) * x))
    (hint₂ : ∀ i ∈ s, IntegrableOn (fun y => 1 - D i y) (Ioi 2))
    (h30₂ : ∀ i ∈ s, ∫ y in Ioi 2, (1 - D i y) ≤ a i)
    (hpot₂ : ∑ i ∈ s, Real.log (1 + a i) ≤ R 2)
    (hintu : ∀ i ∈ s, IntegrableOn (fun y => 1 - D i y) (Ioi (Rinv ε)))
    (h30u : ∀ i ∈ s, ∫ y in Ioi (Rinv ε), (1 - D i y) ≤ b i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hpotu : ∑ i ∈ s, Real.log (1 + b i) ≤ ε) :
    (∫ x in Ioi (1 : ℝ), (1 - ∏ i ∈ s, D i x)) -
      ∫ x in Ioc 1 (Rinv ε), (1 - ∏ i ∈ s, Ds i x) ≤ 5 * ε := by
  have hbase := preprocessing_loss_le s hε0 hε1 hD hmono hint₂ h30₂ hpot₂ hintu h30u hb hpotu
  have hc : 0 < 1 + ε := by linarith
  have hdil_anti : Antitone fun x => 1 - ∏ i ∈ s, D i ((1 + ε) * x) :=
    (antitone_virtualObjective hD hmono).comp_monotone fun x y hxy =>
      mul_le_mul_of_nonneg_left hxy hc.le
  have hs_anti : Antitone fun x => 1 - ∏ i ∈ s, Ds i x := antitone_virtualObjective hDs hmonos
  have hi1 : IntegrableOn (fun x => 1 - ∏ i ∈ s, D i ((1 + ε) * x)) (Ioc 1 (Rinv ε)) :=
    ((hdil_anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun x => 1 - ∏ i ∈ s, Ds i x) (Ioc 1 (Rinv ε)) :=
    ((hs_anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hmono_int : ∫ x in Ioc 1 (Rinv ε), (1 - ∏ i ∈ s, D i ((1 + ε) * x)) ≤
      ∫ x in Ioc 1 (Rinv ε), (1 - ∏ i ∈ s, Ds i x) := by
    refine setIntegral_mono_on hi1 hi2 measurableSet_Ioc fun x hx => ?_
    have : ∏ i ∈ s, Ds i x ≤ ∏ i ∈ s, D i ((1 + ε) * x) :=
      Finset.prod_le_prod₀ (fun i hi => (hDs i hi x).1) (fun i hi => hle i hi x hx)
    linarith
  linarith

/-- **Preprocessing loss for the actual dilated curves.** Let `0 < ε < 1`, and for each `i ∈ s`
let `rr i` be concave on `[0, 1]` with `rr i 1 ≥ 0` and `virtualQuantile (rr i) (1 + ε) < 1` (no
continuity hypothesis on `rr i` is needed). Assume the virtual tails `1 - virtualCDF (rr i)` are
integrable on `(2, ∞)` and `(Rinv ε, ∞)` with their respective integrals bounded above by
`a i` and nonnegative `b i`, with `∑ i ∈ s, log (1 + a i) ≤ R 2` and
`∑ i ∈ s, log (1 + b i) ≤ ε`. The bound at `2` implies `0 ≤ a i` for each `i ∈ s`.
Then the original objective on `(1, ∞)` minus the truncated dilated objective on `(1, Rinv ε]`
is at most `5 * ε`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.1, Algorithm 1, and §5.2,
near-optimality (Lemmas 14–15); this curve-level corollary is derived here from
`preprocessing_loss_le_of_le`. -/
theorem preprocessing_loss_dilateCurve {ι : Type*} (s : Finset ι) {rr : ι → ℝ → ℝ}
    {a b : ι → ℝ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (rr i)) (hr1 : ∀ i ∈ s, 0 ≤ rr i 1)
    (ha1 : ∀ i ∈ s, virtualQuantile (rr i) (1 + ε) < 1)
    (hint₂ : ∀ i ∈ s, IntegrableOn (fun y => 1 - virtualCDF (rr i) y) (Ioi 2))
    (h30₂ : ∀ i ∈ s, ∫ y in Ioi 2, (1 - virtualCDF (rr i) y) ≤ a i)
    (hpot₂ : ∑ i ∈ s, Real.log (1 + a i) ≤ R 2)
    (hintu : ∀ i ∈ s, IntegrableOn (fun y => 1 - virtualCDF (rr i) y) (Ioi (Rinv ε)))
    (h30u : ∀ i ∈ s, ∫ y in Ioi (Rinv ε), (1 - virtualCDF (rr i) y) ≤ b i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hpotu : ∑ i ∈ s, Real.log (1 + b i) ≤ ε) :
    (∫ x in Ioi (1 : ℝ), (1 - ∏ i ∈ s, virtualCDF (rr i) x)) -
      ∫ x in Ioc 1 (Rinv ε), (1 - ∏ i ∈ s, virtualCDF
        (dilateCurve (rr i) (1 + ε) (Rinv ε) (virtualQuantile (rr i) (1 + ε))) x) ≤ 5 * ε := by
  have hc : (0 : ℝ) < 1 + ε := by linarith
  refine preprocessing_loss_le_of_le s hε0 hε1
    (fun i _ y => ⟨virtualCDF_nonneg _ y, measureReal_le_one⟩)
    (fun i _ => virtualCDF_monotone _)
    (fun i _ y => ⟨virtualCDF_nonneg _ y, measureReal_le_one⟩)
    (fun i _ => virtualCDF_monotone _) (fun i hi x hx => ?_) hint₂ h30₂ hpot₂ hintu h30u hb
    hpotu
  exact virtualLaw_dilateCurve_real_Iio_le hc (hr i hi) (hr1 i hi) (ha1 i hi) ⟨hx.1.le, hx.2⟩

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
