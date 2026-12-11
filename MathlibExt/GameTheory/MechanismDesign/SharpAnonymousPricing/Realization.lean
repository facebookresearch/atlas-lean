/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Statement
public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveTransform

@[expose] public section

/-! # Regular laws are exactly the laws of their revenue curves (JQ Fact 5 / Fact 6)

* `isRegular_valueLaw`: every continuous concave curve `r` with `r(0), r(1) ≥ 0` is realized:
  `valueLaw r` is regular in the sense of `Statement.lean` and its revenue curve is `r` on
  `[0, 1]` (including the endpoint mass `r(0)`).
* `valueLaw_revenueCurve`: conversely every regular law is the law of its revenue curve.
* Consequence, JQ Lemma 2 for laws (`tailorLaw`): tailoring a regular law's curve gives a regular
  law with pointwise larger CDF (so every anonymous price earns no more, `apRevenueAt_anti`),
  the same endpoint mass, and the same virtual-value law above `κ`.

The virtual-value law of a regular law is `virtualLaw (revenueCurve μ)`, as in JQ Fact 5.2. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {μ : Measure ℝ}

/-! ## Prices at a quantile -/

section Prob

variable [IsProbabilityMeasure μ]

/-- For a probability measure `μ`, `leftCDF μ` is monotone. -/
lemma leftCDF_mono : Monotone (leftCDF μ) := fun _ _ h => measureReal_mono (Iio_subset_Iio h)

/-- For a probability measure `μ`, `μ.real (Ici p) = 1 - leftCDF μ p`. -/
lemma real_Ici_eq (p : ℝ) : μ.real (Ici p) = 1 - leftCDF μ p := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]; rfl

/-- The set `{p : ℝ | 0 ≤ p ∧ leftCDF μ p ≤ 1 - q}` of nonnegative prices at which the strict
lower-tail mass `leftCDF μ p` is at most `1 - q`. -/
def priceSet (μ : Measure ℝ) (q : ℝ) : Set ℝ := {p : ℝ | 0 ≤ p ∧ leftCDF μ p ≤ 1 - q}

omit [IsProbabilityMeasure μ] in
lemma zero_mem_priceSet (h0 : μ (Iio 0) = 0) {q : ℝ} (hq1 : q ≤ 1) : (0 : ℝ) ∈ priceSet μ q :=
  ⟨le_rfl, by simp [leftCDF, measureReal_def, h0]; linarith⟩

/-- For a probability measure `μ` and `0 < q`, `priceSet μ q` is bounded above. -/
lemma bddAbove_priceSet {q : ℝ} (hq0 : 0 < q) : BddAbove (priceSet μ q) := by
  have ht := tendsto_measure_Iic_atTop μ
  rw [measure_univ] at ht
  have hlt : ENNReal.ofReal (1 - q) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  obtain ⟨x, hx⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
  refine ⟨x + 1, fun p hp => ?_⟩
  by_contra hpx
  push Not at hpx
  have h1 : μ (Iic x) ≤ μ (Iio p) :=
    measure_mono fun y (hy : y ≤ x) => show y < p by linarith
  have h2 : μ (Iio p) ≤ ENNReal.ofReal (1 - q) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hp.2
  exact absurd (lt_of_le_of_lt (h1.trans h2) hx) (lt_irrefl _)

/-- Left continuity at the quantile price: for a probability measure `μ` supported on `[0, ∞)`
(`μ (Iio 0) = 0`) and `q ≤ 1`, `leftCDF μ (quantilePrice μ q) ≤ 1 - q`. -/
lemma leftCDF_quantilePrice_le (h0 : μ (Iio 0) = 0) {q : ℝ} (hq1 : q ≤ 1) :
    leftCDF μ (quantilePrice μ q) ≤ 1 - q := by
  set s := quantilePrice μ q
  have hne : (priceSet μ q).Nonempty := ⟨0, zero_mem_priceSet h0 hq1⟩
  have hU : Iio s = ⋃ n : ℕ, Iio (s - 1 / ((n : ℝ) + 1)) := by
    ext y
    simp only [mem_Iio, mem_iUnion]
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hmono : Monotone fun n : ℕ => Iio (s - 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    apply Iio_subset_Iio
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hle : μ (Iio s) ≤ ENNReal.ofReal (1 - q) := by
    rw [hU, hmono.measure_iUnion]
    refine iSup_le fun n => ?_
    have hlt : s - 1 / ((n : ℝ) + 1) < sSup (priceSet μ q) := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      change s - 1 / ((n : ℝ) + 1) < s
      linarith
    obtain ⟨p', hp', hlt'⟩ := exists_lt_of_lt_csSup hne hlt
    calc μ (Iio (s - 1 / ((n : ℝ) + 1))) ≤ μ (Iio p') := measure_mono (Iio_subset_Iio hlt'.le)
      _ = ENNReal.ofReal (leftCDF μ p') := (ofReal_measureReal (measure_ne_top _ _)).symm
      _ ≤ ENNReal.ofReal (1 - q) := ENNReal.ofReal_le_ofReal hp'.2
  unfold leftCDF
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hle

/-- For a probability law `μ` on `[0, ∞)`, `q ∈ (0, 1]` and `p ≥ 0`, `p ≤ quantilePrice μ q ↔
leftCDF μ p ≤ 1 - q`. -/
lemma le_quantilePrice_iff (h0 : μ (Iio 0) = 0) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) {p : ℝ}
    (hp : 0 ≤ p) : p ≤ quantilePrice μ q ↔ leftCDF μ p ≤ 1 - q := by
  constructor
  · intro h
    exact (leftCDF_mono h).trans (leftCDF_quantilePrice_le h0 hq1)
  · intro h
    exact le_csSup (bddAbove_priceSet hq0) ⟨hp, h⟩

/-- For a probability law `μ` on `[0, ∞)` and `q ∈ (0, 1]`, `0 ≤ quantilePrice μ q`. -/
lemma quantilePrice_nonneg (h0 : μ (Iio 0) = 0) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 ≤ quantilePrice μ q :=
  le_csSup (bddAbove_priceSet hq0) (zero_mem_priceSet h0 hq1)

end Prob

/-- For `q ≠ 0`, `revenueCurve μ q = q * quantilePrice μ q`. -/
lemma revenueCurve_of_ne {q : ℝ} (hq : q ≠ 0) : revenueCurve μ q = q * quantilePrice μ q := by
  simp [revenueCurve, hq]

/-! ## Every regular law is the law of its revenue curve -/

lemma revenueCurve_zero_nonneg (hμ : IsRegular μ) : 0 ≤ revenueCurve μ 0 := by
  have := hμ.1.1
  refine ge_of_tendsto hμ.2.1 ?_
  filter_upwards [eventually_ge_atTop 0] with p hp
  have : leftCDF μ p ≤ 1 := measureReal_le_one
  exact mul_nonneg hp (by linarith)

/-- `Pr_μ[x ≥ p] = max {q ∈ [0,1] : p q ≤ r_μ(q)}` for a regular law. -/
theorem real_Ici_eq_sellQuantile (hμ : IsRegular μ) (p : ℝ) :
    μ.real (Ici p) = sellQuantile (revenueCurve μ) p := by
  have := hμ.1.1
  have h0 := hμ.1.2
  set G := μ.real (Ici p) with hG
  have hG0 : 0 ≤ G := measureReal_nonneg
  have hG1 : G ≤ 1 := measureReal_le_one
  have hr0 := revenueCurve_zero_nonneg hμ
  have hrq : ∀ q ∈ Icc (0 : ℝ) 1, 0 ≤ revenueCurve μ q := by
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · exact hr0
    · rw [revenueCurve_of_ne hq0]
      exact mul_nonneg hq.1 (quantilePrice_nonneg h0 (lt_of_le_of_ne hq.1 (Ne.symm hq0)) hq.2)
  unfold sellQuantile
  rcases lt_or_ge p 0 with hp | hp
  · -- negative prices always sell
    have hG' : G = 1 := by
      rw [hG, real_Ici_eq]
      have : leftCDF μ p = 0 := by
        have h := measure_mono_null (Iio_subset_Iio hp.le) h0
        simp [leftCDF, measureReal_def, h]
      rw [this]; ring
    have hset : sellSet (revenueCurve μ) p = Icc 0 1 := by
      ext q
      simp only [sellSet, mem_ofPred_eq, and_iff_left_iff_imp]
      intro hq
      nlinarith [hrq q hq, hq.1]
    rw [hset, csSup_Icc zero_le_one, hG']
  · have hset : sellSet (revenueCurve μ) p = Icc 0 G := by
      ext q
      simp only [sellSet, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨hq, hpq⟩
        refine ⟨hq.1, ?_⟩
        rcases eq_or_lt_of_le hq.1 with rfl | hq0
        · exact hG0
        · rw [revenueCurve_of_ne hq0.ne'] at hpq
          have : p ≤ quantilePrice μ q := by nlinarith
          have h := (le_quantilePrice_iff h0 hq0 hq.2 hp).mp this
          rw [hG, real_Ici_eq]; linarith
      · rintro ⟨hq0, hqG⟩
        refine ⟨⟨hq0, hqG.trans hG1⟩, ?_⟩
        rcases eq_or_lt_of_le hq0 with rfl | hq0'
        · simpa using hr0
        · rw [revenueCurve_of_ne hq0'.ne']
          have h : leftCDF μ p ≤ 1 - q := by rw [hG, real_Ici_eq] at hqG; linarith
          have := (le_quantilePrice_iff h0 hq0' (hqG.trans hG1) hp).mpr h
          nlinarith
    rw [hset, csSup_Icc hG0]

/-- JQ Fact 6 (uniqueness): a regular law is the law of its revenue curve. -/
theorem valueLaw_revenueCurve (hμ : IsRegular μ) : valueLaw (revenueCurve μ) = μ := by
  have := hμ.1.1
  have hc := hμ.2.2.1
  have hr := hμ.2.2.2
  refine Measure.ext_of_Ici _ _ fun a => ?_
  have h := valueLaw_real_Ici hr hc (revenueCurve_zero_nonneg hμ) a
  rw [← real_Ici_eq_sellQuantile hμ a, measureReal_def, measureReal_def] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

/-! ## Every admissible curve is the curve of a regular law -/

section Curve

variable {r : ℝ → ℝ}

/-- For a concave curve `r` on `[0, 1]` with `r(0), r(1) ≥ 0` and any `p ≤ 0`, `sellQuantile r p
= 1`. -/
lemma sellQuantile_eq_one_of_nonpos (hr : ConcaveOn ℝ (Icc 0 1) r) (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1)
    {p : ℝ} (hp : p ≤ 0) : sellQuantile r p = 1 := by
  have : sellSet r p = Icc 0 1 := by
    ext q
    simp only [sellSet, mem_ofPred_eq, and_iff_left_iff_imp]
    intro hq
    have hch : 0 ≤ chord r 0 q := by
      simpa [chord] using mul_nonneg h0 (sub_nonneg.mpr hq.2)
    exact (mul_nonpos_of_nonpos_of_nonneg hp hq.1).trans
      (hch.trans (chord_le hr h1 le_rfl zero_lt_one hq.1 hq.2))
  rw [sellQuantile, this, csSup_Icc zero_le_one]

/-- For a continuous concave curve `r` on `[0, 1]` with `r(0) ≥ 0`, `leftCDF (valueLaw r) p = 1
- sellQuantile r p`. -/
lemma leftCDF_valueLaw (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (p : ℝ) : leftCDF (valueLaw r) p = 1 - sellQuantile r p :=
  valueLaw_real_Iio hr hc h0 p

/-- For a continuous concave curve `r` on `[0, 1]` with `r(0), r(1) ≥ 0` and `q ∈ (0, 1]`,
`quantilePrice (valueLaw r) q = r q / q`. -/
lemma quantilePrice_valueLaw (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    quantilePrice (valueLaw r) q = r q / q := by
  have hch : 0 ≤ chord r 0 q := by
    simpa [chord] using mul_nonneg h0 (sub_nonneg.mpr hq1)
  have hrq : 0 ≤ r q := hch.trans (chord_le hr h1 le_rfl zero_lt_one hq0.le hq1)
  have hset : {p : ℝ | 0 ≤ p ∧ leftCDF (valueLaw r) p ≤ 1 - q} = Icc 0 (r q / q) := by
    ext p
    simp only [mem_ofPred_eq, mem_Icc, leftCDF_valueLaw hr hc h0]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      have hqs : q ≤ sellQuantile r p := by linarith
      have hmem := mem_sellSet_of_le hr h0 (sellQuantile_mem hc h0 p) hq0 hqs
      rw [le_div_iff₀ hq0]; exact hmem.2
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      rw [le_div_iff₀ hq0] at h
      have : q ≤ sellQuantile r p := le_csSup (bddAbove_sellSet p) ⟨⟨hq0.le, hq1⟩, h⟩
      linarith
  unfold quantilePrice
  rw [hset, csSup_Icc (div_nonneg hrq hq0.le)]

/-- Realization of a concave revenue curve (Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Fact
5): if `r` is concave and continuous on `[0, 1]` with `r(0) ≥ 0` and `r(1) ≥ 0`, then `valueLaw
r` satisfies `IsRegular (valueLaw r)` and `revenueCurve (valueLaw r) q = r q` for every `q ∈ [0,
1]`. -/
theorem isRegular_valueLaw (hr : ConcaveOn ℝ (Icc 0 1) r) (hc : ContinuousOn r (Icc 0 1))
    (h0 : 0 ≤ r 0) (h1 : 0 ≤ r 1) :
    IsRegular (valueLaw r) ∧ ∀ q ∈ Icc (0 : ℝ) 1, revenueCurve (valueLaw r) q = r q := by
  have htend : Tendsto (fun p => p * (1 - leftCDF (valueLaw r) p)) atTop (𝓝 (r 0)) := by
    refine (tendsto_mul_valueLaw_real_Ici hr hc h0).congr fun p => ?_
    rw [leftCDF_valueLaw hr hc h0, valueLaw_real_Ici hr hc h0]; ring
  have hcurve : ∀ q ∈ Icc (0 : ℝ) 1, revenueCurve (valueLaw r) q = r q := by
    intro q hq
    rcases eq_or_ne q 0 with rfl | hq0
    · simp [revenueCurve, htend.limUnder_eq]
    · rw [revenueCurve_of_ne hq0,
        quantilePrice_valueLaw hr hc h0 h1 (lt_of_le_of_ne hq.1 (Ne.symm hq0)) hq.2]
      field_simp
  refine ⟨⟨⟨inferInstance, ?_⟩, ?_, ?_, ?_⟩, hcurve⟩
  · have h := leftCDF_valueLaw hr hc h0 0
    rw [sellQuantile_eq_one_of_nonpos hr h0 h1 le_rfl, sub_self, leftCDF, measureReal_def] at h
    exact (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (measure_ne_top _ _)
  · rw [hcurve 0 ⟨le_rfl, zero_le_one⟩]; exact htend
  · exact hc.congr hcurve
  · exact hr.congr (fun q hq => (hcurve q hq).symm)

end Curve

/-! ## JQ Lemma 2 for laws -/

/-- Anonymous pricing is antitone in CDFs: raising every CDF lowers every `AP(p)`, `p ≥ 0`. -/
theorem apRevenueAt_anti {n : ℕ} {μ ν : Fin n → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
    (hle : ∀ i p, leftCDF (μ i) p ≤ leftCDF (ν i) p) {p : ℝ} (hp : 0 ≤ p) :
    apRevenueAt ν p ≤ apRevenueAt μ p := by
  unfold apRevenueAt
  have : ∏ i, leftCDF (μ i) p ≤ ∏ i, leftCDF (ν i) p :=
    Finset.prod_le_prod₀ (fun i _ => measureReal_nonneg) (fun i _ => hle i p)
  nlinarith

/-- Curves agreeing on `[0, 1]` have equal `virtualQuantile` at every `x`. -/
lemma virtualQuantile_congr {f g : ℝ → ℝ} (h : ∀ q ∈ Icc (0 : ℝ) 1, f q = g q) (x : ℝ) :
    virtualQuantile f x = virtualQuantile g x := by
  have hs : ∀ u ∈ Ioo (0 : ℝ) 1, rightSlope f u = rightSlope g u := by
    intro u hu
    refine Filter.EventuallyEq.derivWithin_eq ?_ (h u ⟨hu.1.le, hu.2.le⟩)
    filter_upwards [Ioo_mem_nhdsGT hu.2] with q hq
    exact h q ⟨hu.1.le.trans hq.1.le, hq.2.le⟩
  unfold virtualQuantile virtualSet
  congr 2
  ext u
  simp only [mem_ofPred_eq]
  exact ⟨fun ⟨hu, hx⟩ => ⟨hu, (hs u hu) ▸ hx⟩, fun ⟨hu, hx⟩ => ⟨hu, (hs u hu).symm ▸ hx⟩⟩

/-- **Tailoring a regular law's revenue curve at `a` (step toward Lemma 2).** Let `μ` satisfy
`IsRegular μ`, `0 ≤ a < 1`, `0 ≤ κ`, and `rightSlope (revenueCurve μ) u ≤ κ` for every `u ∈ [a,
1)`. Then `ν = valueLaw (tailor (revenueCurve μ) a)` is regular, has pointwise larger `leftCDF`
(`leftCDF μ p ≤ leftCDF ν p` for all `p`), preserves the endpoint value `revenueCurve ν 0 =
revenueCurve μ 0`, and has the same upper-tail virtual-value mass `(virtualLaw (revenueCurve
ν)).real (Ici x) = (virtualLaw (revenueCurve μ)).real (Ici x)` for all `x > κ`. This statement
contains no OPT comparison and does not assert the full monopoly-price or special-buyer
conclusions of Lemma 2. -/
theorem tailorLaw (hμ : IsRegular μ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ u ∈ Ico a 1, rightSlope (revenueCurve μ) u ≤ κ) :
    IsRegular (valueLaw (tailor (revenueCurve μ) a)) ∧
      (∀ p, leftCDF μ p ≤ leftCDF (valueLaw (tailor (revenueCurve μ) a)) p) ∧
      revenueCurve (valueLaw (tailor (revenueCurve μ) a)) 0 = revenueCurve μ 0 ∧
      ∀ x, κ < x → (virtualLaw (revenueCurve (valueLaw (tailor (revenueCurve μ) a)))).real (Ici x) =
        (virtualLaw (revenueCurve μ)).real (Ici x) := by
  have := hμ.1.1
  have hc := hμ.2.2.1
  have hr := hμ.2.2.2
  set r := revenueCurve μ
  have h0 : 0 ≤ r 0 := revenueCurve_zero_nonneg hμ
  have h1 : 0 ≤ r 1 := by
    rw [show r 1 = revenueCurve μ 1 from rfl, revenueCurve_of_ne one_ne_zero, one_mul]
    exact quantilePrice_nonneg hμ.1.2 one_pos le_rfl
  have hrt := concaveOn_tailor hr a
  have hct := continuousOn_tailor hc a
  have ht0 : tailor r a 0 = r 0 := tailor_zero hr h1 ha0 ha1
  have ht1 : tailor r a 1 = 0 := tailor_one hr h1 ha0 ha1
  obtain ⟨hreg, hcurve⟩ := isRegular_valueLaw hrt hct (by rw [ht0]; exact h0) (by rw [ht1])
  refine ⟨hreg, fun p => ?_, ?_, fun x hx => ?_⟩
  · have hν := leftCDF_valueLaw hrt hct (by rw [ht0]; exact h0) p
    have hμp : leftCDF μ p = 1 - sellQuantile r p := by
      have := real_Ici_eq_sellQuantile hμ p
      rw [real_Ici_eq] at this; linarith
    rw [hν, hμp]
    linarith [tailor_sellQuantile_le hr h0 h1 ha0 ha1 p]
  · rw [hcurve 0 ⟨le_rfl, zero_le_one⟩, ht0]
  · rw [virtualLaw_real_Ici hreg.2.2.2, virtualLaw_real_Ici hr, virtualQuantile_congr hcurve,
      virtualQuantile_tailor hr h0 h1 ha0 ha1 hκ0 hκ hx]

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
