/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Laws from a concave revenue curve (Jin–Lu–Qi–Tang–Xiao, Appendix A, Fact 5)

A revenue-quantile curve `r : [0, 1] → ℝ` determines a value law and a virtual-value law by
evaluating a uniform quantile `U ∈ (0, 1]`:

* the value is the price at quantile `U`, `r(U)/U`;
* the virtual value is the right derivative `∂₊r(U)`.

For a continuous concave curve with `r(0) ≥ 0` we prove the threshold descriptions of JQ Fact 5:

* `Pr[r(U)/U ≥ p] = max {q ∈ [0, 1] : p q ≤ r(q)}` for every real `p` (Fact 5.1, with
  acceptance at equality, so an atom at the top price is kept);
* `Pr[∂₊r(U) ≥ x] = sup ({0} ∪ {u ∈ (0, 1) : x ≤ ∂₊r(u)})` for every real `x` (Fact 5.2), which
  needs only concavity; if `∂₊r = c` on `(a, b)` with `0 ≤ a < b ≤ 1`, this tail at `c` is at
  least `b`, so a flat piece of `∂₊r` becomes an atom of the virtual value;
* the limiting revenue: the seller's receipt `p · Pr[r(U)/U ≥ p]` tends to `r(0)` as `p → ∞`.
  This limit is a revenue, not a probability atom of the value, and a finite price may or may
  not earn it: the constant curve `r = 1` earns `1` at every `p ≥ 1`, while `r(q) = 1 - q` earns
  `p/(1 + p) < 1` at every `p ≥ 0`.

No density or bounded-support assumption is needed.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, “Tight approximation ratio of anonymous
pricing”, STOC 2019, arXiv:1811.00763, Appendix A, Fact 5. We use `≥` in the selling-quantile
formulation (`p q ≤ r(q)`, that is `r(q)/q ≥ p`) and in the virtual tail (`x ≤ ∂₊r(u)`); under
the literal `≤` of the displayed formulas the triangular example of the tests differs (its
maximum is `1`, while the price `2` sells with probability `1/4`). The virtual tail uses a
supremum over `(0, 1)` with `0` adjoined. The endpoint limit is how Fact 6 there defines
`r_i(0)`.

The last section bounds `∏ i, x i - ∏ i, y i` by `∑ i, (x i - y i)` for `0 ≤ y i ≤ x i ≤ 1`
(`prod_sub_prod_le_sum`) and deduces that `x ↦ 1 - ∏ i, (1 - G i x)` is integrable on `(0, ∞)`
for `[0, 1]`-valued integrable `G i` (`integrableOn_one_sub_prod`). -/

open MeasureTheory Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

/-- The uniform quantile law on `(0, 1]`. -/
noncomputable def quantileLaw : Measure ℝ := volume.restrict (Ioc 0 1)

instance instIsProbabilityMeasureQuantileLaw : IsProbabilityMeasure quantileLaw :=
  ⟨by simp [quantileLaw, Real.volume_Ioc]⟩

/-- The value law of a revenue curve: the price `r(u)/u` at a uniform quantile `u`. -/
noncomputable def valueLaw (r : ℝ → ℝ) : Measure ℝ := quantileLaw.map (fun u => r u / u)

/-- The right derivative `∂₊r(u)`. -/
noncomputable def rightSlope (r : ℝ → ℝ) (u : ℝ) : ℝ := derivWithin r (Ioi u) u

/-- The virtual-value law of a revenue curve: `∂₊r(u)` at a uniform quantile `u`. -/
noncomputable def virtualLaw (r : ℝ → ℝ) : Measure ℝ := quantileLaw.map (rightSlope r)

instance instIsProbabilityMeasureValueLaw (r : ℝ → ℝ) : IsProbabilityMeasure (valueLaw r) := by
  unfold valueLaw; infer_instance

instance instIsProbabilityMeasureVirtualLaw (r : ℝ → ℝ) : IsProbabilityMeasure (virtualLaw r) := by
  unfold virtualLaw; infer_instance

variable {r : ℝ → ℝ}

/-- For `0 ≤ s`, a set `A` with `(0, s) ⊆ A ∩ (0, 1] ⊆ [0, s] ∪ {1}` has quantile mass `s`. -/
lemma quantileLaw_real_eq_of_between {A : Set ℝ} {s : ℝ} (hs0 : 0 ≤ s)
    (h1 : Ioo 0 s ⊆ A ∩ Ioc 0 1) (h2 : A ∩ Ioc 0 1 ⊆ Icc 0 s ∪ {1}) :
    (volume (A ∩ Ioc 0 1)).toReal = s := by
  have hle : volume (A ∩ Ioc 0 1) ≤ ENNReal.ofReal s := by
    calc volume (A ∩ Ioc 0 1) ≤ volume (Icc 0 s ∪ {1}) := measure_mono h2
      _ ≤ volume (Icc 0 s) + volume ({1} : Set ℝ) := measure_union_le _ _
      _ = ENNReal.ofReal s := by simp [Real.volume_Icc]
  have hge : ENNReal.ofReal s ≤ volume (A ∩ Ioc 0 1) := by
    calc ENNReal.ofReal s = volume (Ioo 0 s) := by simp [Real.volume_Ioo]
      _ ≤ _ := measure_mono h1
  rw [le_antisymm hle hge, ENNReal.toReal_ofReal hs0]

/-! ## Fact 5.1: the value law -/

/-- The set of quantiles at which price `p` still sells. -/
def sellSet (r : ℝ → ℝ) (p : ℝ) : Set ℝ := {q ∈ Icc (0 : ℝ) 1 | p * q ≤ r q}

/-- Concavity and `r(0) ≥ 0` make `r(q)/q` nonincreasing: `sellSet` is down-closed. -/
lemma mem_sellSet_of_le (hr : ConcaveOn ℝ (Icc 0 1) r) (h0 : 0 ≤ r 0) {p q q' : ℝ}
    (hq : q ∈ sellSet r p) (hq' : 0 < q') (hqq : q' ≤ q) : q' ∈ sellSet r p := by
  obtain ⟨⟨_, hq1⟩, hpq⟩ := hq
  have hqpos : 0 < q := lt_of_lt_of_le hq' hqq
  set t := q' / q with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := (div_le_one hqpos).mpr hqq
  have hconc := hr.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
    (⟨hqpos.le, hq1⟩ : q ∈ Icc (0 : ℝ) 1) (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  have hpt : (1 - t) • (0 : ℝ) + t • q = q' := by
    simp only [smul_eq_mul, mul_zero, zero_add, ht]; field_simp
  rw [hpt] at hconc
  simp only [smul_eq_mul] at hconc
  refine ⟨⟨hq'.le, le_trans hqq hq1⟩, ?_⟩
  have : t * (p * q) = p * q' := by rw [ht]; field_simp
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - t) h0, mul_le_mul_of_nonneg_left hpq ht0]

/-- For a curve continuous on `[0, 1]`, the quantiles meeting a fixed price form a closed set. -/
lemma isClosed_sellSet (hc : ContinuousOn r (Icc 0 1)) (p : ℝ) : IsClosed (sellSet r p) := by
  have hf : ContinuousOn (fun q => r q - p * q) (Icc 0 1) :=
    hc.sub (continuousOn_const.mul continuousOn_id)
  have h := hf.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
  convert h using 1
  ext q; simp [sellSet, sub_nonneg]

/-- If the revenue at quantile zero is nonnegative, zero lies in the selling set at every price. -/
lemma zero_mem_sellSet (h0 : 0 ≤ r 0) (p : ℝ) : (0 : ℝ) ∈ sellSet r p :=
  ⟨⟨le_rfl, zero_le_one⟩, by simpa using h0⟩

/-- The selling set at any price is bounded above. -/
lemma bddAbove_sellSet (p : ℝ) : BddAbove (sellSet r p) := ⟨1, fun _ hq => hq.1.2⟩

/-- The supremum of the quantiles in `[0, 1]` with `p q ≤ r(q)`. For a continuous curve
with nonnegative left endpoint, `sellQuantile_mem` shows it is a maximum. -/
noncomputable def sellQuantile (r : ℝ → ℝ) (p : ℝ) : ℝ := sSup (sellSet r p)

/-- For a continuous curve on `[0, 1]` with nonnegative left endpoint, the supremum of
the selling quantiles belongs to the selling set. -/
lemma sellQuantile_mem (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) (p : ℝ) :
    sellQuantile r p ∈ sellSet r p :=
  (isClosed_sellSet hc p).csSup_mem ⟨0, zero_mem_sellSet h0 p⟩ (bddAbove_sellSet p)

/-- For a curve continuous on `[0, 1]`, its price per quantile is measurable almost everywhere
under the uniform quantile law; that law ignores zero. -/
lemma aemeasurable_price (hc : ContinuousOn r (Icc 0 1)) :
    AEMeasurable (fun u => r u / u) quantileLaw :=
  ContinuousOn.aemeasurable ((hc.mono Ioc_subset_Icc_self).div continuousOn_id
    (fun _ hu => hu.1.ne')) measurableSet_Ioc

/-- JQ Fact 5.1: for a continuous concave curve on `[0, 1]` with `0 ≤ r(0)`, the probability
that the value `r(U)/U` reaches a real price `p` is `max {q ∈ [0, 1] : p q ≤ r(q)}`. -/
theorem valueLaw_real_Ici (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (p : ℝ) :
    (valueLaw r).real (Ici p) = sellQuantile r p := by
  have hs := sellQuantile_mem hc h0 p
  rw [measureReal_def, valueLaw, Measure.map_apply_of_aemeasurable (aemeasurable_price hc)
    measurableSet_Ici, quantileLaw, Measure.restrict_apply' measurableSet_Ioc]
  refine quantileLaw_real_eq_of_between hs.1.1 ?_ ?_
  · intro u hu
    have hmem := mem_sellSet_of_le hr h0 hs hu.1 hu.2.le
    refine ⟨?_, hu.1, hmem.1.2⟩
    simp only [mem_preimage, mem_Ici]
    rw [le_div_iff₀ hu.1]; exact hmem.2
  · rintro u ⟨hu, hu0, hu1⟩
    simp only [mem_preimage, mem_Ici] at hu
    rw [le_div_iff₀ hu0] at hu
    exact Or.inl ⟨hu0.le, le_csSup (bddAbove_sellSet p) ⟨⟨hu0.le, hu1⟩, hu⟩⟩

/-- For a continuous concave curve on `[0, 1]` with `0 ≤ r(0)` and any real `p`, the
left-continuous CDF of the value law is `Pr[r(U)/U < p] = 1 - max {q ∈ [0, 1] : p q ≤ r(q)}`. -/
theorem valueLaw_real_Iio (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (p : ℝ) :
    (valueLaw r).real (Iio p) = 1 - sellQuantile r p := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ,
    valueLaw_real_Ici hr hc h0 p]

/-- For a curve continuous on `[0, 1]` with `0 ≤ r(0)`, if the selling quantile `s` at price
`p` is below `1`, the price exhausts the curve there: `p s = r(s)`. -/
lemma mul_sellQuantile_eq (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) {p : ℝ}
    (hs1 : sellQuantile r p < 1) : p * sellQuantile r p = r (sellQuantile r p) := by
  set s := sellQuantile r p
  have hs := sellQuantile_mem hc h0 p
  refine le_antisymm hs.2 (not_lt.mp fun hlt => ?_)
  have hcont : ContinuousWithinAt (fun q => r q - p * q) (Ioc s 1) s :=
    ((hc s hs.1).sub (continuousWithinAt_const.mul continuousWithinAt_id)).mono
      (fun q hq => ⟨le_trans hs.1.1 hq.1.le, hq.2⟩)
  have hev : ∀ᶠ q in 𝓝[Ioc s 1] s, 0 < r q - p * q :=
    hcont.eventually (lt_mem_nhds (by linarith))
  have : (𝓝[Ioc s 1] s).NeBot := left_nhdsWithin_Ioc_neBot hs1
  obtain ⟨q, hpos, hq⟩ := (hev.and (self_mem_nhdsWithin : Ioc s 1 ∈ 𝓝[Ioc s 1] s)).exists
  have : q ≤ s := le_csSup (bddAbove_sellSet p) ⟨⟨le_trans hs.1.1 hq.1.le, hq.2⟩, by linarith⟩
  exact absurd hq.1 (not_lt.mpr this)

/-- For a continuous concave curve on `[0, 1]` with `0 ≤ r(0)`, as the common price tends
to infinity, its expected receipt `p · Pr[r(U)/U ≥ p]` tends to `r(0)`. -/
theorem tendsto_mul_valueLaw_real_Ici (hr : ConcaveOn ℝ (Icc 0 1) r)
    (hc : ContinuousOn r (Icc 0 1)) (h0 : 0 ≤ r 0) :
    Tendsto (fun p => p * (valueLaw r).real (Ici p)) atTop (𝓝 (r 0)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
  have hMr : ∀ q ∈ Icc (0 : ℝ) 1, r q ≤ M := fun q hq => hM ⟨q, hq, rfl⟩
  -- eventually `p * s(p) = r(s(p))`
  have hev : ∀ᶠ p in atTop, p * (valueLaw r).real (Ici p) = r (sellQuantile r p) := by
    filter_upwards [eventually_gt_atTop (max (r 1) 0)] with p hp
    rw [valueLaw_real_Ici hr hc h0 p]
    refine mul_sellQuantile_eq hc h0 ?_
    have hs := sellQuantile_mem hc h0 p
    refine lt_of_le_of_ne hs.1.2 fun h1 => ?_
    have := hs.2; rw [h1] at this
    linarith [le_max_left (r 1) 0]
  -- `s(p) → 0` within `[0, 1]`
  have hs0 : Tendsto (sellQuantile r) atTop (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun p =>
      (sellQuantile_mem hc h0 p).1⟩
    have hb : Tendsto (fun p : ℝ => M / p) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun p => (sellQuantile_mem hc h0 p).1.1) ?_
    filter_upwards [eventually_gt_atTop 0] with p hp
    have hs := sellQuantile_mem hc h0 p
    rw [le_div_iff₀ hp]
    linarith [hs.2, hMr _ hs.1, mul_comm p (sellQuantile r p)]
  exact (tendsto_congr' hev).mpr ((hc 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hs0)

/-! ## Fact 5.2: the virtual-value law -/

/-- The right derivative of a concave curve is nonincreasing on `(0, 1)`. -/
theorem antitoneOn_rightSlope (hr : ConcaveOn ℝ (Icc 0 1) r) :
    AntitoneOn (rightSlope r) (Ioo 0 1) := by
  have h := hr.neg.monotoneOn_rightDeriv
  rw [interior_Icc] at h
  intro x hx y hy hxy
  have := h hx hy hxy
  simp only [derivWithin.neg] at this
  unfold rightSlope
  linarith

/-- The quantiles in `(0, 1)` whose virtual value is at least `x`. -/
def virtualSet (r : ℝ → ℝ) (x : ℝ) : Set ℝ := {u ∈ Ioo (0 : ℝ) 1 | x ≤ rightSlope r u}

/-- The supremum of zero and the quantiles with right slope at least `x`. For a concave curve
this is the virtual upper-tail probability `Pr[∂₊r(U) ≥ x]`. -/
noncomputable def virtualQuantile (r : ℝ → ℝ) (x : ℝ) : ℝ := sSup (insert 0 (virtualSet r x))

/-- The virtual-threshold set with zero adjoined is bounded above. -/
lemma bddAbove_insert_virtualSet (x : ℝ) : BddAbove (insert 0 (virtualSet r x)) :=
  ⟨1, by rintro u (rfl | hu); exacts [zero_le_one, hu.1.2.le]⟩

/-- The supremum defining the virtual quantile is nonnegative because its set includes zero. -/
lemma virtualQuantile_nonneg (x : ℝ) : 0 ≤ virtualQuantile r x :=
  le_csSup (bddAbove_insert_virtualSet x) (mem_insert _ _)

/-- The virtual quantile at any threshold is at most one. -/
lemma virtualQuantile_le_one (x : ℝ) : virtualQuantile r x ≤ 1 :=
  csSup_le (insert_nonempty _ _) (by rintro u (rfl | hu); exacts [zero_le_one, hu.1.2.le])

/-- JQ Fact 5.2: for a concave curve on `[0, 1]` and any real `x`,
`Pr[∂₊r(U) ≥ x] = sup ({0} ∪ {u ∈ (0, 1) : x ≤ ∂₊r(u)})`. -/
theorem virtualLaw_real_Ici (hr : ConcaveOn ℝ (Icc 0 1) r) (x : ℝ) :
    (virtualLaw r).real (Ici x) = virtualQuantile r x := by
  rw [measureReal_def, virtualLaw, Measure.map_apply_of_aemeasurable
    (show AEMeasurable (rightSlope r) quantileLaw from (measurable_derivWithin_Ioi r).aemeasurable)
    measurableSet_Ici, quantileLaw,
    Measure.restrict_apply' measurableSet_Ioc]
  refine quantileLaw_real_eq_of_between (virtualQuantile_nonneg x) ?_ ?_
  · intro u hu
    obtain ⟨w, hw, huw⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) hu.2
    rcases hw with rfl | hw
    · exact absurd hu.1 (not_lt.mpr huw.le)
    have hu1 : u < 1 := lt_trans huw hw.1.2
    have hle : rightSlope r w ≤ rightSlope r u :=
      antitoneOn_rightSlope hr ⟨hu.1, hu1⟩ hw.1 huw.le
    exact ⟨le_trans hw.2 hle, hu.1, hu1.le⟩
  · rintro u ⟨hu, hu0, hu1⟩
    rcases eq_or_lt_of_le hu1 with h | h
    · exact Or.inr h
    · exact Or.inl ⟨hu0.le, le_csSup (bddAbove_insert_virtualSet x)
        (mem_insert_of_mem _ ⟨⟨hu0, h⟩, hu⟩)⟩

/-- For a concave curve on `[0, 1]` and any real `x`, the left-continuous virtual-value CDF is
`D(x) = Pr[∂₊r(U) < x] = 1 - virtualQuantile r x`. -/
theorem virtualLaw_real_Iio (hr : ConcaveOn ℝ (Icc 0 1) r) (x : ℝ) :
    (virtualLaw r).real (Iio x) = 1 - virtualQuantile r x := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ,
    virtualLaw_real_Ici hr x]

/-- For `0 ≤ a < b ≤ 1`, if the right slope equals `c` on `(a, b)`, the supremum of quantiles
with right slope at least `c` is at least `b`. For concave curves this supremum equals the
virtual upper-tail probability by `virtualLaw_real_Ici`. -/
theorem le_virtualQuantile_of_flat {a b c : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (hflat : ∀ u ∈ Ioo a b, rightSlope r u = c) :
    b ≤ virtualQuantile r c := by
  refine le_of_forall_lt fun y hy => ?_
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hy hab : max y a < b)
  have hua : a < u := lt_of_le_of_lt (le_max_right _ _) hu1
  have hmem : u ∈ virtualSet r c :=
    ⟨⟨lt_of_le_of_lt ha hua, lt_of_lt_of_le hu2 hb⟩, (hflat u ⟨hua, hu2⟩).ge⟩
  exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hu1)
    (le_csSup (bddAbove_insert_virtualSet c) (mem_insert_of_mem _ hmem))

/-! ## Products of numbers in `[0, 1]` -/

/-- For `x, y : Fin n → ℝ` with `0 ≤ y i ≤ x i ≤ 1` for all `i`, `∏ i, x i - ∏ i, y i ≤ ∑ i, (x
i - y i)`. -/
theorem prod_sub_prod_le_sum : ∀ {n : ℕ} (x y : Fin n → ℝ), (∀ i, 0 ≤ y i) →
    (∀ i, y i ≤ x i) → (∀ i, x i ≤ 1) → ∏ i, x i - ∏ i, y i ≤ ∑ i, (x i - y i)
  | 0, _, _, _, _, _ => by simp
  | n + 1, x, y, hy, hyx, hx1 => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := prod_sub_prod_le_sum (fun i => x i.succ) (fun i => y i.succ) (fun i => hy _)
      (fun i => hyx _) (fun i => hx1 _)
    have hX : ∏ i : Fin n, x i.succ ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (hy _).trans (hyx _)) (fun i _ => hx1 _)
    have hY : 0 ≤ ∏ i : Fin n, y i.succ := Finset.prod_nonneg fun i _ => hy _
    have h0 := hy 0
    have h01 := hyx 0
    have hx0 := hx1 0
    have hS : 0 ≤ ∑ i : Fin n, (x i.succ - y i.succ) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hyx _)
    have e : x 0 * ∏ i : Fin n, x i.succ - y 0 * ∏ i : Fin n, y i.succ =
        (x 0 - y 0) * ∏ i : Fin n, x i.succ +
          y 0 * (∏ i : Fin n, x i.succ - ∏ i : Fin n, y i.succ) := by
      ring
    have h1 := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr h01)
    have h2 := mul_le_mul_of_nonneg_left ih h0
    have h3 : y 0 * ∑ i : Fin n, (x i.succ - y i.succ) ≤ ∑ i : Fin n, (x i.succ - y i.succ) := by
      nlinarith
    linarith

/-- For measurable `[0, 1]`-valued functions `G i : ℝ → ℝ` integrable on `(0, ∞)`, `x ↦ 1 - ∏ i,
(1 - G i x)` is integrable on `(0, ∞)`. -/
theorem integrableOn_one_sub_prod {n : ℕ} {G : Fin n → ℝ → ℝ} (hm : ∀ i, Measurable (G i))
    (hG : ∀ i x, G i x ∈ Icc (0 : ℝ) 1) (hi : ∀ i, IntegrableOn (G i) (Ioi 0)) :
    IntegrableOn (fun x => 1 - ∏ i, (1 - G i x)) (Ioi 0) := by
  refine (integrable_finsetSum Finset.univ fun i _ => hi i).mono' ?_ ?_
  · exact (measurable_const.sub (Finset.measurable_prod _ fun i _ =>
      measurable_const.sub (hm i))).aestronglyMeasurable
  · refine Eventually.of_forall fun x => ?_
    have hle := prod_sub_prod_le_sum (fun _ => (1 : ℝ)) (fun i => 1 - G i x)
      (fun i => by linarith [(hG i x).2]) (fun i => by linarith [(hG i x).1]) (fun _ => le_rfl)
    have hnn : 0 ≤ 1 - ∏ i, (1 - G i x) := by
      have : ∏ i, (1 - G i x) ≤ 1 := Finset.prod_le_one₀ (fun i _ => by linarith [(hG i x).2])
        (fun i _ => by linarith [(hG i x).1])
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [Finset.prod_const_one, sub_sub_cancel] at hle
    simpa only [Finset.sum_apply] using hle

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
