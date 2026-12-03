/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BlackwellMacQueen
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import MathlibExt.Probability.Distributions.BetaMoments

/-!
# Mixed moments of the Dirichlet process

Sethuraman's stick-breaking construction and the Blackwell–MacQueen urn give
identical probabilities for every finite measurable rectangle. Splitting at the first break
and evaluating its beta moments gives a recursion for the moments scaled by the rising
factorial. After cancelling the empty split, the recursion counts each nonempty block once
per member. Expanding at two distinguished indices shows their block sums agree, so one
can fix the last index and separate a new block from a repeat draw. This gives the urn's
single-draw recursion. The blocks are subsets of draw indices, not equality classes of
observed values, so the base measure may have atoms.

## References

* D. Blackwell and J. B. MacQueen, *Ferguson distributions via Pólya urn schemes*,
  Ann. Statist. 1 (1973), 353–355, DOI 10.1214/aos/1176342372.
* J. Sethuraman, *A constructive definition of Dirichlet priors*,
  Statist. Sinica 4 (1994), 639–650.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

private theorem measurable_tail : Measurable (fun z : ℕ → X ↦ fun i : ℕ ↦ z (i + 1)) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply (i + 1)

private theorem map_head_tail (H : Measure X) [IsProbabilityMeasure H] :
    (Measure.infinitePi fun _ : ℕ ↦ H).map (fun z ↦ (z 0, fun i : ℕ ↦ z (i + 1))) =
      H.prod (Measure.infinitePi fun _ : ℕ ↦ H) := by
  have hind := iIndepFun_infinitePi (P := fun _ : ℕ ↦ H) (X := fun _ z ↦ z) (by fun_prop)
  have hd : Disjoint ({0} : Set ℕ) (Set.range fun i : ℕ ↦ i + 1) := by simp
  have h := (hind.indepFun_set _ _ hd (fun i ↦ measurable_pi_apply i)).comp
    (measurable_pi_apply (⟨0, by simp⟩ : ({0} : Set ℕ)))
    (measurable_pi_iff.2 fun i : ℕ ↦
      measurable_pi_apply (⟨i + 1, ⟨i, rfl⟩⟩ : Set.range fun j : ℕ ↦ j + 1))
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply 0).aemeasurable
    measurable_tail.aemeasurable).1 h,
    Measure.infinitePi_map_eval, Measure.map_infinitePi_infinitePi_of_inj Nat.succ_injective]

private theorem stickWeight_succ (b : ℕ → ℝ) (k : ℕ) :
    stickWeight b (k + 1) = (1 - b 0) * stickWeight (fun i ↦ b (i + 1)) k := by
  rw [stickWeight, stickWeight, stickRemainder, stickRemainder, prod_range_succ']
  ring

private theorem stickBreakingMeasure_split (b : ℕ → ℝ) (z : ℕ → X) (hb : b 0 ≤ 1) :
    stickBreakingMeasure b z = ENNReal.ofReal (b 0) • Measure.dirac (z 0) +
      ENNReal.ofReal (1 - b 0) • stickBreakingMeasure (fun i ↦ b (i + 1)) (fun i ↦ z (i + 1)) := by
  ext B hB
  let w : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (stickWeight b k) * B.indicator 1 (z k)
  have hw : (∑' k, w k) = w 0 + ∑' k, w (k + 1) := by
    rw [tsum_eq_add_tsum_ite 0]
    congr 1
    let e : ℕ ≃ {k : ℕ // k ≠ 0} :=
      ⟨fun k ↦ ⟨k + 1, Nat.succ_ne_zero k⟩, fun k ↦ k.val - 1,
        fun k ↦ by simp, fun k ↦ by
          apply Subtype.ext
          change (k.val - 1) + 1 = k.val
          have := k.property
          omega⟩
    calc
      _ = ∑' k : {k : ℕ // k ≠ 0}, w k.val := by
        have he' := (_root_.tsum_subtype ({k | k ≠ 0} : Set ℕ) w).symm
        refine (tsum_congr fun k ↦ ?_).trans he'
        by_cases hk : k = 0 <;> simp [Set.indicator, hk]
      _ = _ := (e.tsum_eq (fun k ↦ w k.val)).symm
  rw [stickBreakingMeasure_apply _ _ hB]
  change (∑' k, w k) = _
  rw [hw, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hB,
    stickBreakingMeasure_apply _ _ hB]
  dsimp only [w]
  simp only [smul_eq_mul, show stickWeight b 0 = b 0 by simp [stickWeight, stickRemainder]]
  rw [← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [stickWeight_succ, ENNReal.ofReal_mul (sub_nonneg.mpr hb), mul_assoc]

private theorem lintegral_head_tail (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {f : ℝ → ℝ≥0∞} {g : X → ℝ≥0∞} {r : ((ℕ → ℝ) × (ℕ → X)) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hr : Measurable r) :
    ∫⁻ p, f (p.1 0) * g (p.2 0) * r (fun i ↦ p.1 (i + 1), fun i ↦ p.2 (i + 1))
      ∂sethuramanMeasure α hα H =
      (∫⁻ b, f b ∂betaMeasure 1 α) * (∫⁻ x, g x ∂H) * ∫⁻ p, r p ∂sethuramanMeasure α hα H := by
  have := isProbabilityMeasureBeta zero_lt_one hα
  let K := betaMeasure 1 α
  let Ktail := Measure.infinitePi fun _ : ℕ ↦ K
  let Htail := Measure.infinitePi fun _ : ℕ ↦ H
  let q : ((ℝ × (ℕ → ℝ)) × (X × (ℕ → X))) → ℝ≥0∞ :=
    fun p ↦ f p.1.1 * g p.2.1 * r (p.1.2, p.2.2)
  have hq : Measurable q := by dsimp [q]; fun_prop
  let bmap (b : ℕ → ℝ) := (b 0, fun i : ℕ ↦ b (i + 1))
  let xmap (x : ℕ → X) := (x 0, fun i : ℕ ↦ x (i + 1))
  have hbmap : Measurable bmap := (measurable_pi_apply 0).prodMk measurable_tail
  have hxmap : Measurable xmap := (measurable_pi_apply 0).prodMk measurable_tail
  change ∫⁻ p, q (Prod.map bmap xmap p) ∂Ktail.prod Htail = _
  rw [← lintegral_map hq (hbmap.prodMap hxmap), ← Measure.map_prod_map Ktail Htail hbmap hxmap]
  rw [show Ktail.map bmap = K.prod Ktail from map_head_tail K,
    show Htail.map xmap = H.prod Htail from map_head_tail H]
  rw [lintegral_prod _ hq.aemeasurable]
  have hInner (b : ℝ × (ℕ → ℝ)) :
      ∫⁻ x, q (b, x) ∂H.prod Htail =
        (f b.1 * ∫⁻ x, g x ∂H) * ∫⁻ z, r (b.2, z) ∂Htail := by
    have hqb : Measurable (fun x ↦ q (b, x)) := hq.comp measurable_prodMk_left
    rw [lintegral_prod _ hqb.aemeasurable]
    simp only [q]
    have hm (x : X) : Measurable (fun z ↦ r (b.2, z)) := hr.comp measurable_prodMk_left
    simp_rw [fun x : X ↦ lintegral_const_mul (μ := Htail) (f b.1 * g x) (hm x)]
    rw [lintegral_mul_const _ (hg.const_mul _), lintegral_const_mul _ hg]
  simp_rw [hInner]
  have hmeas : Measurable (fun b : ℕ → ℝ ↦ ∫⁻ z, r (b, z) ∂Htail) := hr.lintegral_prod_right'
  rw [lintegral_prod _ (by fun_prop : Measurable (fun b : ℝ × (ℕ → ℝ) ↦
    (f b.1 * ∫⁻ x, g x ∂H) * ∫⁻ z, r (b.2, z) ∂Htail)).aemeasurable]
  simp_rw [lintegral_const_mul _ hmeas]
  rw [lintegral_mul_const _ (hf.mul_const _), lintegral_mul_const _ hf,
    show sethuramanMeasure α hα H = Ktail.prod Htail from rfl, lintegral_prod _ hr.aemeasurable]

private noncomputable def dirichletMoment (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {ι : Type*} (s : Finset ι) (A : ι → Set X) : ℝ≥0∞ :=
  ∫⁻ ν, ∏ i ∈ s, ν (A i) ∂dirichletProcess α hα H

private theorem measurable_momentIntegrand {ι : Type*} (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) : Measurable (fun ν : Measure X ↦ ∏ i ∈ s, ν (A i)) :=
  Finset.measurable_fun_prod _ fun i _ ↦ Measure.measurable_coe (hA i)

private theorem dirichletMoment_le_one (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {ι : Type*} (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) : dirichletMoment α hα H s A ≤ 1 := by
  rw [dirichletMoment, dirichletProcess,
    lintegral_map (measurable_momentIntegrand s A hA) measurable_stickBreakingMeasure]
  calc
    _ ≤ ∫⁻ _p, (1 : ℝ≥0∞) ∂sethuramanMeasure α hα H := by
      refine lintegral_mono_ae ?_
      filter_upwards [(sethuraman α hα H).ae_forall_mem_Icc] with p hp
      exact prod_le_one fun i _ ↦ stickBreakingMeasure_apply_le_one hp _ (A i)
    _ = 1 := by simp

private noncomputable def betaCoeff (α : ℝ) (k m : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal x ^ k * ENNReal.ofReal (1 - x) ^ m ∂betaMeasure 1 α

private theorem betaCoeff_eq (α : ℝ) (hα : 0 < α) (k m : ℕ) :
    betaCoeff α k m = ENNReal.ofReal (beta (1 + k) (α + m) / beta 1 α) := by
  have := isProbabilityMeasureBeta zero_lt_one hα
  have hmem := ae_mem_Icc_betaMeasure 1 α
  have hint : Integrable (fun x : ℝ ↦ x ^ k * (1 - x) ^ m) (betaMeasure 1 α) := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hmem] with x hx
    have h₁ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h₂ : 1 - x ≤ 1 := by linarith [hx.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg h₁ _))]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hx.1 hx.2) (pow_nonneg h₁ _)).trans
      (by simpa only [one_mul] using (pow_le_one₀ h₁ h₂ : (1 - x) ^ m ≤ 1))
  have hnonneg : 0 ≤ᵐ[betaMeasure 1 α] fun x : ℝ ↦ x ^ k * (1 - x) ^ m := by
    filter_upwards [hmem] with x hx
    exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  rw [← integral_pow_mul_one_sub_pow_betaMeasure zero_lt_one hα,
    ofReal_integral_eq_lintegral_ofReal hint hnonneg, betaCoeff]
  refine lintegral_congr_ae ?_
  filter_upwards [hmem] with x hx
  rw [ENNReal.ofReal_mul (pow_nonneg hx.1 _), ENNReal.ofReal_pow hx.1,
    ENNReal.ofReal_pow (sub_nonneg.mpr hx.2)]

private noncomputable def rising (α : ℝ) (n : ℕ) : ℝ := Real.Gamma (α + n) / Real.Gamma α

private theorem rising_pos (α : ℝ) (hα : 0 < α) (n : ℕ) : 0 < rising α n :=
  div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hα)

private theorem rising_succ (α : ℝ) (hα : 0 < α) (n : ℕ) :
    rising α (n + 1) = (α + n) * rising α n := by
  have h : 0 < α + (n : ℝ) := by positivity
  rw [rising, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one h.ne', rising, mul_div_assoc]

private theorem rising_mul_betaCoeff (α : ℝ) (hα : 0 < α) (k m : ℕ) :
    ENNReal.ofReal (rising α (k + m + 1)) * betaCoeff α k m =
      ENNReal.ofReal α * (k.factorial : ℝ≥0∞) * ENNReal.ofReal (rising α m) := by
  rw [betaCoeff_eq α hα, ← ENNReal.ofReal_mul (rising_pos α hα _).le,
    ← ENNReal.ofReal_natCast k.factorial, ← ENNReal.ofReal_mul hα.le,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ α * (k.factorial : ℝ))]
  congr 1
  have hαm : 0 < α + (m : ℝ) := by positivity
  have hαkm : 0 < α + ((k + m + 1 : ℕ) : ℝ) := by positivity
  have hG := (Real.Gamma_pos_of_pos hα).ne'
  have hGkm := (Real.Gamma_pos_of_pos hαkm).ne'
  have hG₁ := (Real.Gamma_pos_of_pos (show 0 < α + 1 by positivity)).ne'
  simp only [rising, beta, Real.Gamma_one, one_mul]
  rw [show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring, Real.Gamma_nat_eq_factorial,
    show (k : ℝ) + 1 + (α + m) = α + ((k + m + 1 : ℕ) : ℝ) by push_cast; ring,
    add_comm (1 : ℝ) α, Real.Gamma_add_one hα.ne']
  field_simp

private def meetSets {ι : Type*} (s : Finset ι) (A : ι → Set X) : Set X := ⋂ i ∈ s, A i

private theorem measurableSet_meetSets {ι : Type*} (s : Finset ι) {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) : MeasurableSet (meetSets s A) :=
  MeasurableSet.biInter s.countable_toSet fun i _ ↦ hA i

private theorem dirichletMoment_split (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) :
    dirichletMoment α hα H s A = ∑ t ∈ s.powerset,
      betaCoeff α t.card (s \ t).card * H (meetSets t A) * dirichletMoment α hα H (s \ t) A := by
  classical
  let μ := sethuramanMeasure α hα H
  let S := fun p : (ℕ → ℝ) × (ℕ → X) ↦ stickBreakingMeasure p.1 p.2
  let tail := fun p : (ℕ → ℝ) × (ℕ → X) ↦ (fun i ↦ p.1 (i + 1), fun i ↦ p.2 (i + 1))
  let f (t : Finset ι) (b : ℝ) := ENNReal.ofReal b ^ t.card * ENNReal.ofReal (1 - b) ^ (s \ t).card
  let g (t : Finset ι) := (meetSets t A).indicator (1 : X → ℝ≥0∞)
  let r (t : Finset ι) p := ∏ i ∈ s \ t, S p (A i)
  have hf (t : Finset ι) : Measurable (f t) := by dsimp [f]; fun_prop
  have hg (t : Finset ι) : Measurable (g t) :=
    measurable_one.indicator (measurableSet_meetSets t hA)
  have hr (t : Finset ι) : Measurable (r t) :=
    (measurable_momentIntegrand (s \ t) A hA).comp measurable_stickBreakingMeasure
  rw [dirichletMoment, dirichletProcess,
    lintegral_map (measurable_momentIntegrand s A hA) measurable_stickBreakingMeasure]
  change (∫⁻ p, (∏ i ∈ s, S p (A i)) ∂μ) = _
  have heq : (fun p ↦ ∏ i ∈ s, S p (A i)) =ᵐ[μ]
      fun p ↦ ∑ t ∈ s.powerset, f t (p.1 0) * g t (p.2 0) * r t (tail p) := by
    filter_upwards [(sethuraman α hα H).ae_mem_Icc 0] with p hp
    change p.1 0 ∈ Set.Icc 0 1 at hp
    have hS (i : ι) : S p (A i) = ENNReal.ofReal (p.1 0) * (A i).indicator 1 (p.2 0) +
        ENNReal.ofReal (1 - p.1 0) * S (tail p) (A i) := by
      simp [S, tail, stickBreakingMeasure_split p.1 p.2 hp.2, Measure.dirac_apply' _ (hA i)]
    simp_rw [hS]
    rw [prod_add]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const]
    have hprod : (∏ i ∈ t, (A i).indicator (1 : X → ℝ≥0∞) (p.2 0)) = g t (p.2 0) := by
      simpa only [g, meetSets, Set.indicator, Pi.one_apply, Set.mem_iInter] using
        (Finset.prod_boole (M₀ := ℝ≥0∞) (p := fun i ↦ p.2 0 ∈ A i) (s := t))
    rw [hprod]
    simp only [f, r]
    ac_rfl
  have hmTail : Measurable tail :=
    (measurable_tail.comp measurable_fst).prodMk (measurable_tail.comp measurable_snd)
  have hm (t : Finset ι) : Measurable (fun p ↦ f t (p.1 0) * g t (p.2 0) * r t (tail p)) :=
    (((hf t).comp (by fun_prop)).mul ((hg t).comp (by fun_prop))).mul ((hr t).comp hmTail)
  rw [lintegral_congr_ae heq, lintegral_finsetSum _ (fun t _ ↦ hm t)]
  refine sum_congr rfl fun t _ ↦ ?_
  have hi : ∫⁻ x, g t x ∂H = H (meetSets t A) :=
    lintegral_indicator_one (measurableSet_meetSets t hA)
  rw [lintegral_head_tail α hα H (hf t) (hg t) (hr t), hi, dirichletMoment, dirichletProcess,
    lintegral_map (measurable_momentIntegrand (s \ t) A hA) measurable_stickBreakingMeasure]
  rfl

private noncomputable def scaledMoment (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {ι : Type*} (s : Finset ι) (A : ι → Set X) : ℝ≥0∞ :=
  ENNReal.ofReal (rising α s.card) * dirichletMoment α hα H s A

private noncomputable def blockWeight (α : ℝ) {ι : Type*} (H : Measure X)
    (t : Finset ι) (A : ι → Set X) : ℝ≥0∞ :=
  ENNReal.ofReal α * ((t.card - 1).factorial : ℝ≥0∞) * H (meetSets t A)

private theorem scaledMoment_counted (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) :
    (s.card : ℝ≥0∞) * scaledMoment α hα H s A = ∑ t ∈ s.powerset.erase ∅,
      (t.card : ℝ≥0∞) * (blockWeight α H t A * scaledMoment α hα H (s \ t) A) := by
  let M := scaledMoment α hα H s A
  let F (t : Finset ι) := ENNReal.ofReal α * (t.card.factorial : ℝ≥0∞) * H (meetSets t A) *
    scaledMoment α hα H (s \ t) A
  have hM : ENNReal.ofReal (rising α (s.card + 1)) * dirichletMoment α hα H s A =
      ∑ t ∈ s.powerset, F t := by
    rw [dirichletMoment_split α hα H s A hA, mul_sum]
    refine sum_congr rfl fun t ht ↦ ?_
    have hc : t.card + (s \ t).card = s.card := by
      rw [card_sdiff_of_subset (mem_powerset.1 ht)]
      have := card_le_card (mem_powerset.1 ht)
      omega
    rw [← mul_assoc, ← mul_assoc]
    conv_lhs => rw [← hc, rising_mul_betaCoeff α hα]
    unfold F scaledMoment
    ac_rfl
  have h0 : F ∅ = ENNReal.ofReal α * M := by simp [F, M, meetSets]
  rw [rising_succ α hα, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hα.le
    (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc, add_mul] at hM
  change ENNReal.ofReal α * M + (s.card : ℝ≥0∞) * M = _ at hM
  have hd : ∅ ∈ s.powerset := mem_powerset.2 (empty_subset _)
  rw [← sum_erase_add _ F hd, add_comm (∑ t ∈ s.powerset.erase ∅, F t), h0] at hM
  have hfin : ENNReal.ofReal α * M ≠ ∞ := by
    refine (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
    unfold M scaledMoment
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((dirichletMoment_le_one α hα H s A hA).trans_lt ENNReal.one_lt_top)
  rw [(ENNReal.add_right_inj hfin).1 hM]
  refine sum_congr rfl fun t ht ↦ ?_
  have hpos : t.card ≠ 0 := Nat.ne_of_gt
    (card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.1 ht).1))
  have hfac : (t.card.factorial : ℝ≥0∞) = (t.card : ℝ≥0∞) * ((t.card - 1).factorial : ℝ≥0∞) := by
    exact_mod_cast (Nat.mul_factorial_pred hpos).symm
  unfold F blockWeight
  rw [hfac]
  ac_rfl

omit [MeasurableSpace X] in
private theorem incidence_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : Finset ι → ℝ≥0∞) :
    (∑ i ∈ s, ∑ t ∈ s.powerset.erase ∅ with i ∈ t, f t) =
      ∑ t ∈ s.powerset.erase ∅, (t.card : ℝ≥0∞) * f t := by
  calc
    ∑ i ∈ s, ∑ t ∈ s.powerset.erase ∅ with i ∈ t, f t =
        ∑ i ∈ s, ∑ t ∈ s.powerset.erase ∅, if i ∈ t then f t else 0 := by
      exact sum_congr rfl fun i _ ↦ sum_filter _ _
    _ = ∑ t ∈ s.powerset.erase ∅, ∑ i ∈ s, if i ∈ t then f t else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun t ht ↦ ?_
      rw [← sum_filter (· ∈ t) (fun _ ↦ f t), sum_const, nsmul_eq_mul]
      have h : s.filter (· ∈ t) = t := by
        ext i
        simp only [mem_filter, and_iff_right_iff_imp]
        exact fun hi ↦ mem_powerset.1 (mem_erase.1 ht).2 hi
      rw [h]

omit [MeasurableSpace X] in
private theorem sum_powerset_pivot {ι : Type*} [DecidableEq ι] (s : Finset ι) {a : ι}
    (ha : a ∈ s) (f : Finset ι → ℝ≥0∞) :
    ∑ t ∈ s.powerset.erase ∅ with a ∈ t, f t = ∑ t ∈ (s.erase a).powerset, f (insert a t) := by
  refine sum_bij' (fun t _ ↦ t.erase a) (fun t _ ↦ insert a t) ?_ ?_ ?_ ?_ (fun t ht ↦ ?_)
  · intro t ht
    exact mem_powerset.2 (erase_subset_erase _ (mem_powerset.1 (mem_erase.1 (mem_filter.1 ht).1).2))
  · intro t ht
    have hsub : t ⊆ s.erase a := mem_powerset.1 ht
    exact mem_filter.2 ⟨mem_erase.2 ⟨by simp, mem_powerset.2 (insert_subset ha
      (hsub.trans (erase_subset _ _)))⟩, mem_insert_self _ _⟩
  · intro t ht
    exact insert_erase (mem_filter.1 ht).2
  · intro t ht
    rw [erase_insert (notMem_mono (mem_powerset.1 ht) (notMem_erase _ _))]
  · rw [insert_erase (mem_filter.1 ht).2]

omit [MeasurableSpace X] in
private theorem meetSets_insert {ι : Type*} [DecidableEq ι] (a : ι) (t : Finset ι) (A : ι → Set X) :
    meetSets (insert a t) A = A a ∩ meetSets t A := by
  ext x
  simp only [meetSets, Set.mem_iInter, mem_insert, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨h a (Or.inl rfl), fun i hi ↦ h i (Or.inr hi)⟩
  · rintro ⟨ha, h⟩ i (rfl | hi)
    · exact ha
    · exact h i hi

private def intersectAt {ι : Type*} [DecidableEq ι] (A : ι → Set X) (i : ι) (B : Set X) :
    ι → Set X := Function.update A i (A i ∩ B)

private theorem measurableSet_intersectAt {ι : Type*} [DecidableEq ι] {A : ι → Set X}
    (hA : ∀ i, MeasurableSet (A i)) (i : ι) {B : Set X} (hB : MeasurableSet B) (j : ι) :
    MeasurableSet (intersectAt A i B j) := by
  by_cases h : j = i
  · subst j; simpa [intersectAt] using (hA i).inter hB
  · simpa [intersectAt, Function.update_of_ne h] using hA j

omit [MeasurableSpace X] in
private theorem meetSets_intersectAt {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (A : ι → Set X) (i : ι) (B : Set X) (hi : i ∈ t) :
    meetSets t (intersectAt A i B) = B ∩ meetSets t A := by
  ext x
  simp only [meetSets, Set.mem_iInter, Set.mem_inter_iff]
  constructor
  · intro h
    have hv := h i hi
    simp only [intersectAt, Function.update_self, Set.mem_inter_iff] at hv
    refine ⟨hv.2, fun j hj ↦ ?_⟩
    by_cases hj' : j = i
    · simpa [hj'] using hv.1
    · simpa [intersectAt, Function.update_of_ne hj'] using h j hj
  · rintro ⟨hx, h⟩ j hj
    by_cases hj' : j = i
    · subst j; simpa [intersectAt] using And.intro (h i hj) hx
    · simpa [intersectAt, Function.update_of_ne hj'] using h j hj

private theorem scaledMoment_congr {α : ℝ} {hα : 0 < α} {H : Measure X}
    [IsProbabilityMeasure H] {ι : Type*} {s : Finset ι} {A B : ι → Set X}
    (h : ∀ i ∈ s, A i = B i) : scaledMoment α hα H s A = scaledMoment α hα H s B := by
  unfold scaledMoment dirichletMoment
  congr 1
  exact lintegral_congr fun ν ↦ prod_congr rfl fun i hi ↦ by rw [h i hi]

-- Counting the same split once for each of its members gives the average of the
-- distinguished-index sums. Inductively those sums agree: for two distinguished
-- indices, retain the blocks containing both and pair the others by their union.
private theorem scaledMoment_pivot (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) {a : ι} (ha : a ∈ s) :
    scaledMoment α hα H s A = ∑ t ∈ s.powerset.erase ∅ with a ∈ t,
      blockWeight α H t A * scaledMoment α hα H (s \ t) A := by
  induction s using Finset.strongInduction generalizing A a with
  | H s ih =>
    let F (t : Finset ι) := blockWeight α H t A * scaledMoment α hα H (s \ t) A
    let P (j : ι) := ∑ t ∈ s.powerset.erase ∅ with j ∈ t, F t
    have heq (b : ι) (hb : b ∈ s) : P a = P b := by
      by_cases hab : a = b
      · subst b; rfl
      -- Separate the blocks containing both indices from those containing just one.
      let T := s.powerset.erase ∅
      let shared := T.filter fun t ↦ a ∈ t ∧ b ∈ t
      let only (u v : ι) := T.filter fun t ↦ u ∈ t ∧ v ∉ t
      have hsplit (u v : ι) : P u = (∑ t ∈ T.filter (fun t ↦ u ∈ t ∧ v ∈ t), F t) +
          ∑ t ∈ only u v, F t := by
        have hr := sum_filter_add_sum_filter_not (T.filter (u ∈ ·)) (v ∈ ·) F
        simpa only [P, T, only, filter_filter] using hr.symm
      rw [hsplit a b, hsplit b a, show T.filter (fun t ↦ b ∈ t ∧ a ∈ t) = shared by
        ext t; simp [shared, and_comm]]
      congr 1
      let W (u v : Finset ι) := blockWeight α H u A * blockWeight α H v A *
        scaledMoment α hα H (s \ (u ∪ v)) A
      let valid (u v : ι) (p : Finset ι × Finset ι) := u ∈ p.1 ∧ v ∈ p.2 ∧ Disjoint p.1 p.2
      let decidableValid (u v : ι) : DecidablePred (valid u v) := fun p ↦
        inferInstanceAs (Decidable (u ∈ p.1 ∧ v ∈ p.2 ∧ Disjoint p.1 p.2))
      have hexpand (u v : ι) (hv : v ∈ s) : ∑ t ∈ only u v, F t =
          ∑ t ∈ T, ∑ r ∈ T, if valid u v (t, r) then W t r else 0 := by
        have hterm (t : Finset ι) (ht : t ∈ only u v) : F t =
            ∑ r ∈ T, if valid u v (t, r) then W t r else 0 := by
          have ht' : t ⊆ s := mem_powerset.1 (mem_erase.1 (mem_filter.1 ht).1).2
          have hu : u ∈ t := (mem_filter.1 ht).2.1
          have hvt : v ∈ s \ t := mem_sdiff.2 ⟨hv, (mem_filter.1 ht).2.2⟩
          unfold F
          rw [ih _ (sdiff_ssubset ht' ⟨u, hu⟩) A hA hvt, mul_sum]
          rw [← sum_filter (fun r ↦ valid u v (t, r)) (W t)]
          refine sum_congr ?_ fun r _ ↦ ?_
          · ext r
            simp only [T, mem_filter, mem_erase, mem_powerset, valid, hu, true_and]
            constructor
            · rintro ⟨⟨hn, hr⟩, hvr⟩
              exact ⟨⟨hn, hr.trans sdiff_subset⟩, hvr,
                disjoint_left.2 fun j hj hj' ↦ (mem_sdiff.1 (hr hj')).2 hj⟩
            · rintro ⟨⟨hn, hr⟩, hvr, hd⟩
              exact ⟨⟨hn, fun j hj ↦ mem_sdiff.2 ⟨hr hj,
                fun hj' ↦ disjoint_left.1 hd hj' hj⟩⟩, hvr⟩
          · have hsdr : (s \ t) \ r = s \ (t ∪ r) := by
              ext j
              simp only [mem_sdiff, mem_union, not_or]
              tauto
            simp only [W, hsdr, mul_assoc]
        calc
          ∑ t ∈ only u v, F t =
              ∑ t ∈ only u v, ∑ r ∈ T, if valid u v (t, r) then W t r else 0 :=
            sum_congr rfl hterm
          _ = _ := by
            refine sum_subset (filter_subset _ _) fun t ht hnt ↦ ?_
            refine sum_eq_zero fun r _ ↦ ?_
            apply ite_eq_right
            rintro ⟨hu, hv, hd⟩
            exact hnt (mem_filter.2 ⟨ht, hu, fun hvt ↦ disjoint_left.1 hd hvt hv⟩)
      rw [hexpand a b hb, hexpand b a ha]
      calc
        _ = ∑ r ∈ T, ∑ t ∈ T, if valid a b (t, r) then W t r else 0 := sum_comm
        _ = _ := by
          refine sum_congr rfl fun r _ ↦ sum_congr rfl fun t _ ↦ ?_
          have he : valid a b (t, r) ↔ valid b a (r, t) := by
            simp only [valid]
            constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₂, h₁, h₃.symm⟩
          have hw : W t r = W r t := by simp only [W, union_comm t r, mul_comm
            (blockWeight α H t A) (blockWeight α H r A)]
          simp only [he, hw]
    have hs := scaledMoment_counted α hα H s A hA
    change (s.card : ℝ≥0∞) * scaledMoment α hα H s A = _ at hs
    rw [← incidence_sum s F] at hs
    have hsum : (∑ i ∈ s, P i) = (s.card : ℝ≥0∞) * P a := by
      rw [sum_congr (g := fun _ ↦ P a) rfl (fun i hi ↦ (heq i hi).symm), sum_const, nsmul_eq_mul]
    change _ = ∑ i ∈ s, P i at hs
    rw [hsum, mul_comm (s.card : ℝ≥0∞), mul_comm (s.card : ℝ≥0∞)] at hs
    exact (ENNReal.mul_left_inj (by exact_mod_cast (card_pos.mpr ⟨a, ha⟩).ne')
      (ENNReal.natCast_ne_top _)).1 hs

-- Add the distinguished index either as a singleton or to the block of an old index.
-- A block of size k is counted k times in the second alternative, turning (k-1)! into k!.
private theorem scaledMoment_insert (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) {a : ι} (ha : a ∉ s) :
    scaledMoment α hα H (insert a s) A =
      ENNReal.ofReal α * H (A a) * scaledMoment α hα H s A +
        ∑ i ∈ s, scaledMoment α hα H s (intersectAt A i (A a)) := by
  rw [scaledMoment_pivot α hα H _ A hA (mem_insert_self _ _),
    sum_powerset_pivot _ (mem_insert_self _ _), erase_insert ha]
  let F (t : Finset ι) := blockWeight α H (insert a t) A *
    scaledMoment α hα H (insert a s \ insert a t) A
  change ∑ t ∈ s.powerset, F t = _
  have h0 : F ∅ = ENNReal.ofReal α * H (A a) * scaledMoment α hα H s A := by
    have hd : s \ {a} = s := by rw [← erase_eq, erase_eq_of_notMem ha]
    simp [F, blockWeight, meetSets, insert_sdiff_of_mem, hd]
  rw [← sum_erase_add _ F (mem_powerset.2 (empty_subset _)), h0, add_comm]
  congr 1
  let G (t : Finset ι) := ENNReal.ofReal α * ((t.card - 1).factorial : ℝ≥0∞) *
    H (A a ∩ meetSets t A) * scaledMoment α hα H (s \ t) A
  calc
    ∑ t ∈ s.powerset.erase ∅, F t = ∑ t ∈ s.powerset.erase ∅, (t.card : ℝ≥0∞) * G t := by
      refine sum_congr rfl fun t ht ↦ ?_
      have hat : a ∉ t := notMem_mono (mem_powerset.1 (mem_erase.1 ht).2) ha
      have hsd : insert a s \ insert a t = s \ t := by
        ext i; by_cases hi : i = a <;> simp [hi, ha]
      have hpos : t.card ≠ 0 := Nat.ne_of_gt
        (card_pos.2 (nonempty_iff_ne_empty.2 (mem_erase.1 ht).1))
      simp only [F, G, blockWeight, hsd, card_insert_of_notMem hat, Nat.add_sub_cancel,
        meetSets_insert]
      calc
        _ = ENNReal.ofReal α * (t.card : ℝ≥0∞) * ((t.card - 1).factorial : ℝ≥0∞) *
            H (A a ∩ meetSets t A) * scaledMoment α hα H (s \ t) A := by
          have hfac : (t.card.factorial : ℝ≥0∞) =
              (t.card : ℝ≥0∞) * ((t.card - 1).factorial : ℝ≥0∞) := by
            exact_mod_cast (Nat.mul_factorial_pred hpos).symm
          rw [hfac]
          ac_rfl
        _ = _ := by ac_rfl
    _ = ∑ i ∈ s, ∑ t ∈ s.powerset.erase ∅ with i ∈ t, G t := (incidence_sum s G).symm
    _ = _ := by
      refine sum_congr rfl fun i hi ↦ ?_
      rw [scaledMoment_pivot α hα H s _ (measurableSet_intersectAt hA i (hA a)) hi]
      refine sum_congr rfl fun t ht ↦ ?_
      have hit : i ∈ t := (mem_filter.1 ht).2
      have hsame : scaledMoment α hα H (s \ t) (intersectAt A i (A a)) =
          scaledMoment α hα H (s \ t) A := by
        refine scaledMoment_congr fun j hj ↦ ?_
        have hji : j ≠ i := fun h ↦ (mem_sdiff.1 hj).2 (h ▸ hit)
        rw [intersectAt, Function.update_of_ne hji]
      rw [blockWeight, meetSets_intersectAt _ _ _ _ hit, hsame]

private theorem scaledMoment_map {ι κ : Type*} (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] (s : Finset ι) (e : ι ↪ κ) (A : κ → Set X) :
    scaledMoment α hα H (s.map e) A = scaledMoment α hα H s (A ∘ e) := by
  simp only [scaledMoment, dirichletMoment, card_map, prod_map, Function.comp_apply]

private theorem blackwellMacQueen_pi_succ_expand (α : ℝ) (H : Measure X) [IsProbabilityMeasure H]
    {n : ℕ} (A : Fin (n + 1) → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    blackwellMacQueen α H (n + 1) (Set.univ.pi A) = (ENNReal.ofReal (α + n))⁻¹ *
      (ENNReal.ofReal α * H (A (Fin.last n)) *
        blackwellMacQueen α H n (Set.univ.pi (A ∘ Fin.castSucc)) +
        ∑ i, blackwellMacQueen α H n (Set.univ.pi (intersectAt (A ∘ Fin.castSucc) i
          (A (Fin.last n))))) := by
  let μ := blackwellMacQueen α H n
  let P := Set.univ.pi (A ∘ Fin.castSucc)
  let B := A (Fin.last n)
  let d (i : Fin n) (xs : Fin n → X) := B.indicator (1 : X → ℝ≥0∞) (xs i)
  have hB : MeasurableSet B := hA _
  have hm (i : Fin n) : Measurable (d i) :=
    (measurable_one.indicator hB).comp (measurable_pi_apply i)
  have hsum : Measurable (fun xs : Fin n → X ↦ ∑ i, d i xs) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hm i
  have hpred (xs : Fin n → X) : polyaUrnPredictive α H xs B =
      (ENNReal.ofReal (α + n))⁻¹ * (ENNReal.ofReal α * H B + ∑ i, d i xs) := by
    simp only [polyaUrnPredictive, smul_apply, add_apply, sum_apply, smul_eq_mul, d,
      Measure.dirac_apply' _ hB]
  rw [blackwellMacQueen_succ_pi α H A hA]
  change ∫⁻ xs in P, polyaUrnPredictive α H xs B ∂μ = _
  simp_rw [hpred]
  have hadd : Measurable (fun xs : Fin n → X ↦ ENNReal.ofReal α * H B + ∑ i, d i xs) :=
    measurable_const.add hsum
  rw [lintegral_const_mul _ hadd, lintegral_add_left measurable_const, setLIntegral_const,
    lintegral_finsetSum _ (fun i _ ↦ hm i)]
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  have hd : d i = ((fun xs : Fin n → X ↦ xs i) ⁻¹' B).indicator 1 := rfl
  rw [hd, lintegral_indicator_one (measurable_pi_apply i hB),
    Measure.restrict_apply (measurable_pi_apply i hB)]
  congr 1
  ext xs
  simp only [Set.mem_inter_iff, Set.mem_preimage, P, Set.mem_univ_pi]
  constructor
  · rintro ⟨hBi, hP⟩ j
    by_cases hj : j = i
    · subst j; simpa [intersectAt] using And.intro (hP i) hBi
    · simpa [intersectAt, Function.update_of_ne hj] using hP j
  · intro h
    have hi := h i
    simp only [intersectAt, Function.update_self, Set.mem_inter_iff] at hi
    refine ⟨hi.2, fun j ↦ ?_⟩
    by_cases hj : j = i
    · simpa [hj] using hi.1
    · simpa [intersectAt, Function.update_of_ne hj] using h j

/-- **The moments of the Dirichlet process are the Blackwell–MacQueen urn** (Blackwell–MacQueen
1973): `E[∏ᵢ G(Aᵢ)] = P(X₀ ∈ A₀, …, X_{n-1} ∈ A_{n-1})` for the urn's first `n` draws. -/
theorem lintegral_dirichletProcess_prod (α : ℝ) (hα : 0 < α) (H : Measure X)
    [IsProbabilityMeasure H] {n : ℕ} (A : Fin n → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    ∫⁻ ν, ∏ i, ν (A i) ∂dirichletProcess α hα H = blackwellMacQueen α H n (Set.univ.pi A) := by
  induction n with
  | zero => exact lintegral_dirichletProcess_prod_of_le_two α hα H (by omega) A hA
  | succ n ih =>
    let e : Fin n ↪ Fin (n + 1) := Fin.castSuccEmb
    let s : Finset (Fin (n + 1)) := univ.map e
    let a := Fin.last n
    have ha : a ∉ s := by simp [s, e, a]
    have hs : insert a s = univ := by
      ext i
      induction i using Fin.lastCases with
      | last => simp [a]
      | cast i => simp [s, e]
    let C : Fin n → Set X := A ∘ Fin.castSucc
    have hC (i : Fin n) : MeasurableSet (C i) := hA (Fin.castSucc i)
    have hreindex (i : Fin n) : intersectAt A (e i) (A a) ∘ e = intersectAt C i (A a) := by
      funext j
      change Function.update A (e i) (A (e i) ∩ A a) (e j) =
        Function.update C i (C i ∩ A a) j
      by_cases hj : j = i
      · subst j; rw [Function.update_self, Function.update_self]; rfl
      · rw [Function.update_of_ne (fun h ↦ hj (e.injective h)), Function.update_of_ne hj]
        rfl
    let d := ENNReal.ofReal (α + n)
    let R := ENNReal.ofReal (rising α n)
    let U := ENNReal.ofReal α * H (A a) * blackwellMacQueen α H n (Set.univ.pi C) +
      ∑ i, blackwellMacQueen α H n (Set.univ.pi (intersectAt C i (A a)))
    have hprev (D : Fin n → Set X) (hD : ∀ i, MeasurableSet (D i)) :
        scaledMoment α hα H univ D = R * blackwellMacQueen α H n (Set.univ.pi D) := by
      simp only [scaledMoment, card_univ, Fintype.card_fin, dirichletMoment, ih D hD, R]
    have hstep : scaledMoment α hα H univ A = R * U := by
      rw [← hs, scaledMoment_insert α hα H s A hA ha]
      simp only [s, scaledMoment_map, sum_map, hreindex, U]
      change ENNReal.ofReal α * H (A a) * scaledMoment α hα H univ C +
        (∑ i, scaledMoment α hα H univ (intersectAt C i (A a))) = _
      rw [hprev C hC]
      have hterms (i : Fin n) := hprev _ (measurableSet_intersectAt hC i (hA a))
      simp_rw [hterms, ← mul_sum, mul_left_comm (ENNReal.ofReal α * H (A a)), ← mul_add]
    have hmoment : R * (d * dirichletMoment α hα H univ A) = R * U := by
      rw [← hstep, scaledMoment, card_univ, Fintype.card_fin, rising_succ α hα,
        ENNReal.ofReal_mul (by positivity)]
      change R * (d * _) = (d * R) * _
      ac_rfl
    have hr : R ≠ 0 := (ENNReal.ofReal_pos.2 (rising_pos α hα n)).ne'
    have hd : d ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hc : d * dirichletMoment α hα H univ A = U :=
      (ENNReal.mul_right_inj hr ENNReal.ofReal_ne_top).1 hmoment
    rw [blackwellMacQueen_pi_succ_expand α H A hA]
    change dirichletMoment α hα H univ A = d⁻¹ * U
    rw [← hc, ← mul_assoc, ENNReal.inv_mul_cancel hd ENNReal.ofReal_ne_top, one_mul]

end ProbabilityTheory
