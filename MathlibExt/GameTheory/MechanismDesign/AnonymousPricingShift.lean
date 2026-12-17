/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.ShiftCutSelection
public import MathlibExt.GameTheory.MechanismDesign.ShiftVirtualObjective
public import MathlibExt.GameTheory.MechanismDesign.ShiftAnonymousFeasibility
import MathlibExt.GameTheory.MechanismDesign.AnonymousPriceHighPriceLimit
import MathlibExt.GameTheory.MechanismDesign.RevenueCurveIntegral

@[expose] public section

/-! # Lemma 8 of Jin, Lu, Qi, Tang and Xiao: the shift step

Instance: independent buyers `0, …, n`; buyer `0` is a special buyer `μ₀` whose left CDF is
`p / (p + r₀)` at every price `p > 1`, with `r₀ ≥ 1/2`; buyer `i + 1` has the law `valueLaw rᵢ` of a
curve `rᵢ` continuous and concave on `[0, 1]`, `rᵢ(0) ≥ 0`, nondecreasing on `[0, aᵢ]` and
linear from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`, `0 < aᵢ < 1`, with monopoly price `rᵢ(aᵢ)/aᵢ > 1`.
Feasibility means that the expected receipt of every common posted price `p > 1` is at most `1`.

`exists_shift`: for a feasible instance there are cuts `zᵢ ∈ [0, aᵢ]` such that
* the virtual objective does not decrease:
  `r₀ + ∑ᵢ rᵢ(0) + ∫ (1 - ∏ᵢ (1 - Pr[Φᵢ ≥ x])) ≤ 1 + ∫ (1 - ∏ᵢ (1 - Pr[Φ̃ᵢ ≥ x]))`;
* the shifted instance, a special buyer `ν₀` with left CDF `p / (p + 1)` for `p > 1` and the laws of
  the curves `shift rᵢ aᵢ zᵢ` (which vanish at `0`), is feasible.

The cuts are constructed (`exists_cuts`): a threshold `θ` and the intermediate value theorem when
`r₀ + ∑ rᵢ(0) < 1 ≤ r₀ + ∑ rᵢ(aᵢ)`; `zᵢ = 0` when `r₀ + ∑ rᵢ(0) = 1`; `zᵢ = aᵢ` when
`r₀ + ∑ rᵢ(aᵢ) < 1`. `r₀ + ∑ rᵢ(0) > 1` is excluded by feasibility through Lemma 10, the limit of
the receipt at high prices (`AnonymousPriceHighPriceLimit`). The special buyers enter only
through their left CDFs at prices `p > 1`; nothing is assumed at prices `p ≤ 1`, and no maximizing
price is assumed.

The source states the objective as Myerson revenue through Fact 1; here it is the virtual
objective itself.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, Lemma 8 and its proof with Algorithm 4 (Appendix C.3),
Lemma 10.
-/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

private lemma integral_one_sub_prod_nonneg {n : ℕ} (s : Fin n → ℝ → ℝ) :
    0 ≤ ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (s i)).real (Ici x))) := by
  refine setIntegral_nonneg measurableSet_Ioi fun x _ => ?_
  have : ∏ i, (1 - (virtualLaw (s i)).real (Ici x)) ≤ 1 :=
    Finset.prod_le_one₀
      (fun i _ => by linarith [measureReal_le_one (μ := virtualLaw (s i)) (s := Ici x)])
      (fun i _ => by linarith [measureReal_nonneg (μ := virtualLaw (s i)) (s := Ici x)])
  linarith

private lemma one_sub_prod_le_sum' : ∀ {n : ℕ} (t : Fin n → ℝ), (∀ i, 0 ≤ t i) → (∀ i, t i ≤ 1) →
    1 - ∏ i, (1 - t i) ≤ ∑ i, t i
  | 0, _, _, _ => by simp
  | n + 1, t, h0, h1 => by
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have ih := one_sub_prod_le_sum' (fun i => t i.succ) (fun i => h0 _) (fun i => h1 _)
    have hP : 0 ≤ ∏ i : Fin n, (1 - t i.succ) :=
      Finset.prod_nonneg fun i _ => by linarith [h1 i.succ]
    have hP1 : ∏ i : Fin n, (1 - t i.succ) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => by linarith [h1 i.succ]) (fun i _ => by linarith [h0 i.succ])
    nlinarith [h0 0, h1 0]

/-- The ex ante bound: the objective is at most `∑ᵢ rᵢ(aᵢ)` (Main Lemma 4 and a union bound). -/
private lemma exAnte {n : ℕ} {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1) (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (h0 : ∀ i, 0 ≤ r i 0) :
    ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (r i)).real (Ici x))) ≤
      ∑ i, r i (a i) := by
  have hmax : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, r i x ≤ r i (a i) := by
    intro i x hx
    have hpk : 0 ≤ r i (a i) :=
      (h0 i).trans (hmono i ⟨le_rfl, (ha0 i).le⟩ ⟨(ha0 i).le, le_rfl⟩ (ha0 i).le)
    rcases le_total x (a i) with hxa | hax
    · exact hmono i ⟨hx.1, hxa⟩ ⟨(ha0 i).le, le_rfl⟩ hxa
    · rw [hlin i x ⟨hax, hx.2⟩]
      have h1a : 0 < 1 - a i := by linarith [ha1 i]
      rw [div_le_iff₀ h1a]; nlinarith [hx.2]
  have hI : ∀ i, IntegrableOn (fun x => (virtualLaw (r i)).real (Ici x)) (Ioi 0) := fun i =>
    integrableOn_virtualLaw_real_Ici (hr i) (hc i)
  have hle : ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (r i)).real (Ici x))) ≤
      ∫ x in Ioi 0, ∑ i, (virtualLaw (r i)).real (Ici x) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_)
      (integrable_finsetSum _ fun i _ => hI i) (Eventually.of_forall fun x => ?_)
    · have : ∏ i, (1 - (virtualLaw (r i)).real (Ici x)) ≤ 1 :=
        Finset.prod_le_one₀
          (fun i _ => by linarith [measureReal_le_one (μ := virtualLaw (r i)) (s := Ici x)])
          (fun i _ => by linarith [measureReal_nonneg (μ := virtualLaw (r i)) (s := Ici x)])
      simp only [Pi.zero_apply]
      linarith
    · exact one_sub_prod_le_sum' _ (fun i => measureReal_nonneg) (fun i => measureReal_le_one)
  rw [integral_finsetSum _ fun i _ => hI i] at hle
  have hval : ∀ i, ∫ x in Ioi 0, (virtualLaw (r i)).real (Ici x) = r i (a i) - r i 0 := by
    intro i
    have := add_integral_virtualLaw_real_Ici_eq (hr i) (hc i) ⟨(ha0 i).le, (ha1 i).le⟩ (hmax i)
    linarith
  simp only [hval, Finset.sum_sub_distrib] at hle
  linarith

/-- **Lemma 8.** Let the special buyers `μ₀` and `ν₀` have left CDFs `p / (p + r₀)` and `p / (p
+ 1)` at every price `p > 1`, with `r₀ ≥ 1/2`, and let each `rᵢ` be continuous and concave on
`[0, 1]` with `rᵢ(0) ≥ 0`, nondecreasing on `[0, aᵢ]`, linear from `(aᵢ, rᵢ(aᵢ))` to `(1, 0)`,
`0 < aᵢ < 1` and `aᵢ < rᵢ(aᵢ)`. If the instance `μ₀, valueLaw r₁, …` earns at most `1` at every
price `p > 1`, there are cuts `zᵢ ∈ [0, aᵢ]` such that `r₀ + ∑ᵢ rᵢ(0) + ∫_{(0,∞)} (1 - ∏ᵢ (1 -
Pr[Φᵢ ≥ x])) dx ≤ 1 + ∫_{(0,∞)} (1 - ∏ᵢ (1 - Pr[Φ̃ᵢ ≥ x])) dx`, where `Φᵢ` and `Φ̃ᵢ` have the
virtual laws `virtualLaw rᵢ` and `virtualLaw (shift rᵢ aᵢ zᵢ)`, and the instance `ν₀`, `valueLaw
(shift r₁ a₁ z₁), …` earns at most `1` at every price `p > 1`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, Proc. 51st STOC (2019), pp. 674–685;
arXiv:1811.00763v1, Lemma 8 (Appendix C.3). -/
theorem exists_shift {n : ℕ} (μ₀ ν₀ : Measure ℝ) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure ν₀] {r : Fin n → ℝ → ℝ} {a : Fin n → ℝ} {r₀ : ℝ}
    (hr : ∀ i, ConcaveOn ℝ (Icc 0 1) (r i)) (hc : ∀ i, ContinuousOn (r i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ r i 0) (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1)
    (hmono : ∀ i, MonotoneOn (r i) (Icc 0 (a i)))
    (hlin : ∀ i, ∀ q ∈ Icc (a i) 1, r i q = r i (a i) * (1 - q) / (1 - a i))
    (hv : ∀ i, a i < r i (a i)) (hr₀ : 1 / 2 ≤ r₀)
    (hF₀ : ∀ p, 1 < p → μ₀.real (Iio p) = p / (p + r₀))
    (hG₀ : ∀ p, 1 < p → ν₀.real (Iio p) = p / (p + 1))
    (hfeas : ∀ p, 1 < p → ∫ v, anonymousReceipt p v ∂Measure.pi
      (Fin.cons μ₀ fun i => valueLaw (r i) : Fin (n + 1) → Measure ℝ) ≤ 1) :
    ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ a i) ∧
      r₀ + ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (r i)).real (Ici x))) ≤
        1 + ∫ x in Ioi 0,
          (1 - ∏ i, (1 - (virtualLaw (shift (r i) (a i) (z i))).real (Ici x))) ∧
      ∀ p, 1 < p → ∫ v, anonymousReceipt p v ∂Measure.pi
        (Fin.cons ν₀ fun i => valueLaw (shift (r i) (a i) (z i)) : Fin (n + 1) → Measure ℝ) ≤
          1 := by
  have hr₀0 : 0 ≤ r₀ := by linarith
  have hprob : ∀ i, IsProbabilityMeasure
      ((Fin.cons μ₀ fun i => valueLaw (r i) : Fin (n + 1) → Measure ℝ) i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ‹IsProbabilityMeasure μ₀›
    · simp only [Fin.cons_succ]; infer_instance
  have hmv : ∀ i, 1 < r i (a i) / a i := fun i => by
    rw [lt_div_iff₀ (ha0 i)]; linarith [hv i]
  -- Lemma 10: feasibility forces `r₀ + ∑ rᵢ(0) ≤ 1`
  have hlow : r₀ + ∑ i, r i 0 ≤ 1 := by
    set f : Fin (n + 1) → ℝ → ℝ :=
      Fin.cons (fun p => p / (p + r₀)) fun i p => (valueLaw (r i)).real (Iio p)
    have hlim := tendsto_mul_one_sub_prod f (Fin.cons r₀ fun i => r i 0) fun j => by
      refine Fin.cases ?_ (fun i => ?_) j
      · simp only [f, Fin.cons_zero]
        have h1 : Tendsto (fun p : ℝ => r₀ - r₀ ^ 2 / (p + r₀)) atTop (𝓝 (r₀ - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right _ _ tendsto_id))
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with p hp
        have : p + r₀ ≠ 0 := by linarith
        field_simp
        ring
      · simp only [f, Fin.cons_succ]
        refine (tendsto_mul_valueLaw_real_Ici (hr i) (hc i) (h0 i)).congr fun p => ?_
        rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
    rw [Fin.sum_univ_succ] at hlim
    simp only [Fin.cons_zero, Fin.cons_succ] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 1] with p hp
    have := hfeas p hp
    rw [expectedAnonymousRevenue_eq, Fin.prod_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ, hF₀ p hp] at this
    rw [Fin.prod_univ_succ]
    simpa only [f, Fin.cons_zero, Fin.cons_succ] using this
  have hobj : ∀ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ a i) → r₀ + ∑ i, r i (z i) = 1 →
      r₀ + ∑ i, r i 0 + ∫ x in Ioi 0, (1 - ∏ i, (1 - (virtualLaw (r i)).real (Ici x))) ≤
        1 + ∫ x in Ioi 0,
          (1 - ∏ i, (1 - (virtualLaw (shift (r i) (a i) (z i))).real (Ici x))) := by
    intro z hz hsum
    have := sum_add_integral_virtualLaw_le_shift hr hc h0 ha0 ha1 hmono hlin
      (fun i => (hz i).1) (fun i => (hz i).2)
    linarith
  by_cases hhigh : 1 ≤ r₀ + ∑ i, r i (a i)
  · rcases exists_cuts hr hc h0 ha0 ha1 hmono hlin hv hlow hhigh with
      hz0 | ⟨θ, hθ1, z, hz, hsum, hsell, hpeak, hw⟩
    · refine ⟨fun _ => 0, fun i => ⟨le_rfl, (ha0 i).le⟩, hobj _ (fun i => ⟨le_rfl, (ha0 i).le⟩) hz0,
        fun p hp => ?_⟩
      exact (integral_anonymousReceipt_shift_le μ₀ ν₀ hr hc h0 ha0 ha1 hmono hlin hv
        (fun _ => le_rfl) (fun i => (ha0 i).le) hr₀ hz0 (T := Ioi 1) le_rfl hF₀ hG₀
        (fun q _ i => by simpa using h0 i) (fun i _ => hmv i) hfeas hp).trans (hfeas p hp)
    · refine ⟨z, hz, hobj z hz hsum, fun p hp => ?_⟩
      rcases le_or_gt p θ with hpθ | hpθ
      · exact (integral_anonymousReceipt_shift_le μ₀ ν₀ hr hc h0 ha0 ha1 hmono hlin hv
          (fun i => (hz i).1) (fun i => (hz i).2) hr₀ hsum (T := Ioc 1 θ) (fun x hx => hx.1)
          (fun q hq => hF₀ q hq.1) (fun q hq => hG₀ q hq.1)
          (fun q hq i => (mul_le_mul_of_nonneg_right hq.2 (hz i).1).trans (hsell i))
          (fun i hlt => ⟨hmv i, hpeak i hlt⟩) (fun q hq => hfeas q hq.1) ⟨hp, hpθ⟩).trans
          (hfeas p hp)
      · have hbelow : ∀ i, ∀ q ∈ Icc (0 : ℝ) 1, shift (r i) (a i) (z i) q ≤ θ * q := by
          intro i q hq
          rcases le_total q (a i - z i) with hqa | haq
          · rw [shift_eq_of_le (hr i) (ha1 i) (hz i).1 (hz i).2 (hmono i) hq.1 hqa]
            have := hw i (q + z i) ⟨by linarith [hq.1], by linarith⟩
            linarith
          · rw [shift_eq_of_ge (hr i) (ha1 i) (hz i).1 (hz i).2 (hmono i) haq hq.2]
            have hwa := hw i (a i) ⟨(hz i).2, le_rfl⟩
            have hmz : r i (z i) ≤ r i (a i) :=
              hmono i ⟨(hz i).1, (hz i).2⟩ ⟨(ha0 i).le, le_rfl⟩ (hz i).2
            have hden : 0 < 1 - (a i - z i) := by linarith [ha1 i, (hz i).1]
            rw [div_le_iff₀ hden]
            nlinarith [hq.2, (hz i).1]
        have h := integral_anonymousReceipt_cons_eq_of_le_mul ν₀
          (s := fun i => shift (r i) (a i) (z i))
          (fun i => concaveOn_shift (hr i) (ha1 i) (hz i).1 (hz i).2 (hmono i))
          (fun i => continuousOn_shift (hc i) (ha1 i) (hz i).1 (hz i).2)
          (fun i => (shift_zero (hr i) (ha1 i) (hz i).1 (hz i).2 (hmono i)).ge) one_pos hbelow
          hpθ (by linarith) (hG₀ p hp)
        rw [h.1]
        exact h.2.le
  · push Not at hhigh
    refine ⟨a, fun i => ⟨(ha0 i).le, le_rfl⟩, ?_, fun p hp => ?_⟩
    · have h1 := exAnte hr hc ha0 ha1 hmono hlin h0
      have h2 := integral_one_sub_prod_nonneg fun i => shift (r i) (a i) (a i)
      linarith
    · have h := integral_anonymousReceipt_cons_eq_of_le_mul ν₀
        (s := fun i => shift (r i) (a i) (a i))
        (fun i => concaveOn_shift (hr i) (ha1 i) (ha0 i).le le_rfl (hmono i))
        (fun i => continuousOn_shift (hc i) (ha1 i) (ha0 i).le le_rfl)
        (fun i => (shift_zero (hr i) (ha1 i) (ha0 i).le le_rfl (hmono i)).ge) one_pos
        (θ := 1) (fun i q hq => ?_) hp (by linarith) (hG₀ p hp)
      · rw [h.1]
        exact h.2.le
      · rw [shift_eq_of_ge (hr i) (ha1 i) (ha0 i).le le_rfl (hmono i) (by linarith [hq.1]) hq.2]
        simp only [sub_self, zero_mul, zero_div, one_mul]
        exact hq.1

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
