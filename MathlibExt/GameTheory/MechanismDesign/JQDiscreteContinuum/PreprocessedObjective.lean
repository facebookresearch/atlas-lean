/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.PrepAdapter
public import MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum.FiniteRunTopObjective
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Objective accounting for preprocessing and dropped buyers

A dilated buyer with zero cutoff or a tight cutoff chord need not be active:
its virtual CDF is one on the open objective domain `(1,∞)`. This is not a
claim at `x = 1`, where a tight chord can carry an atom. The nonzero intercept
of an original curve is not part of this virtual integral comparison.
-/

open Set MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum

open AnonymousPricingConstant RevenueCurveLaw

/-- For `c > 0`, `r` concave on `[0, 1]` with `r(0) ≥ 0` and `r(1) ≥ 0`, `u ≥ 0`,
`virtualQuantile r c = 0`, and `q ∈ [0, 1]`, `dilateCurve r c u (virtualQuantile r c) q = 0`. -/
theorem dilateCurve_eq_zero_of_cutoff_zero {r : ℝ → ℝ} {c u : ℝ}
    (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1)
    (hu : 0 ≤ u) (ha : virtualQuantile r c = 0) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    dilateCurve r c u (virtualQuantile r c) q = 0 := by
  rw [ha, dilateCurve_eq_chord hc hr hr1 hu le_rfl zero_lt_one hq.1 hq.2,
    dilateCurve_zero hc hr hr0 hr1 hu le_rfl zero_lt_one]
  simp

/-- For `c > 0`, `r` concave and continuous on `[0, 1]` with `r(0) ≥ 0` and `r(1) ≥ 0`, `u ≥ 1`,
`a = virtualQuantile r c < 1`, and either `a = 0` or `r a ≤ c * a`, every `q ∈ [0, 1]` satisfies
`dilateCurve r c u a q ≤ 1 * q`. -/
theorem dilateCurve_le_one_cap_of_drop {r : ℝ → ℝ} {c u : ℝ}
    (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (hcont : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) (hu : 1 ≤ u) (ha1 : virtualQuantile r c < 1)
    (hdrop : virtualQuantile r c = 0 ∨ r (virtualQuantile r c) ≤ c * virtualQuantile r c) :
    ∀ q ∈ Icc (0 : ℝ) 1, dilateCurve r c u (virtualQuantile r c) q ≤ 1 * q := by
  intro q hq
  rcases eq_or_lt_of_le (virtualQuantile_nonneg (r := r) c) with hz | hpos
  · rw [dilateCurve_eq_zero_of_cutoff_zero hc hr hr0 hr1
      (zero_le_one.trans hu) hz.symm hq, one_mul]
    exact hq.1
  let a := virtualQuantile r c
  have ha0 : 0 ≤ a := hpos.le
  have hcap : capCurve r c u a ≤ a := by
    have ht : r a ≤ c * a := hdrop.resolve_left hpos.ne'
    have hd : r a / c ≤ a := (div_le_iff₀ hc).mpr (by simpa only [mul_comm a c] using ht)
    exact (min_le_left _ _).trans hd
  have hu0 := zero_le_one.trans hu
  rw [one_mul]
  by_cases hqa : q ≤ a
  · rw [dilateCurve_eq_capCurve hc hr hr1 hu0 ha1 hq.1 hqa]
    have hm := monotoneOn_capCurve_sub_id hc hr hcont hu hpos
    have h := hm ⟨hq.1, hqa⟩ ⟨ha0, le_rfl⟩ hqa
    change capCurve r c u q - q ≤ capCurve r c u a - a at h
    linarith only [h, hcap]
  · have haq : a ≤ q := (lt_of_not_ge hqa).le
    have hf : dilateCurve r c u a a ≤ a := by
      rw [dilateCurve_eq_capCurve hc hr hr1 hu0 ha1 ha0 le_rfl]
      exact hcap
    rw [dilateCurve_eq_chord hc hr hr1 hu0 ha0 ha1 haq hq.2]
    have hden : 0 < 1 - a := sub_pos.mpr ha1
    apply (div_le_iff₀ hden).mpr
    have hmul := mul_le_mul_of_nonneg_right hf (sub_nonneg.mpr hq.2)
    nlinarith only [hmul, haq]

/-- Under the hypotheses of `dilateCurve_le_one_cap_of_drop`, for every `x > 1`, `virtualCDF
(dilateCurve r c u (virtualQuantile r c)) x = 1`. -/
theorem virtualCDF_dilateCurve_eq_one_of_drop {r : ℝ → ℝ} {c u x : ℝ}
    (hc : 0 < c) (hr : ConcaveOn ℝ (Icc 0 1) r) (hcont : ContinuousOn r (Icc 0 1))
    (hr0 : 0 ≤ r 0) (hr1 : 0 ≤ r 1) (hu : 1 ≤ u) (ha1 : virtualQuantile r c < 1)
    (hdrop : virtualQuantile r c = 0 ∨ r (virtualQuantile r c) ≤ c * virtualQuantile r c)
    (hx : 1 < x) : virtualCDF (dilateCurve r c u (virtualQuantile r c)) x = 1 := by
  have hr' : ConcaveOn ℝ (Icc 0 1) (dilateCurve r c u (virtualQuantile r c)) :=
    concaveOn_dilateCurve hc hr
  have hz := dilateCurve_zero hc hr hr0 hr1 (zero_le_one.trans hu)
    (virtualQuantile_nonneg (r := r) c) ha1
  have hcap := dilateCurve_le_one_cap_of_drop hc hr hcont hr0 hr1 hu ha1 hdrop
  exact virtualCDF_eq_one_of_gt hr' fun w hw => (htop_of_cap hr' hz hcap le_rfl w hw).trans_lt hx

/-- For finite sets `s ⊆ t` and real `γ`, if every `i ∈ t` with `i ∉ s` has `virtualCDF (r i) x
= 1` for all `x > 1`, then `hybridP1Objective s r γ = hybridP1Objective t r γ`. -/
theorem hybridP1Objective_eq_of_dropped_cdf_one {ι : Type*} {s t : Finset ι}
    {r : ι → ℝ → ℝ} (γ : ℝ) (hst : s ⊆ t)
    (hdrop : ∀ i ∈ t, i ∉ s → ∀ x > 1, virtualCDF (r i) x = 1) :
    hybridP1Objective s r γ = hybridP1Objective t r γ := by
  unfold hybridP1Objective
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have h : hybridCDFProduct s r x = hybridCDFProduct t r x :=
    Finset.prod_subset hst fun i hi hn => hdrop i hi hn x hx
  change 1 - hybridCDFProduct s r x * Real.exp (-Q (max x γ)) =
    1 - hybridCDFProduct t r x * Real.exp (-Q (max x γ))
  rw [h]

/-- `discreteP1Objective t r` is `2 + ∫ x in Ioi 1, (1 - hybridCDFProduct t r x)`. -/
noncomputable def discreteP1Objective {ι : Type*} (t : Finset ι) (r : ι → ℝ → ℝ) : ℝ :=
  2 + ∫ x in Ioi (1 : ℝ), (1 - hybridCDFProduct t r x)

private theorem cdf_product_mem {ι : Type*} (s : Finset ι) (r : ι → ℝ → ℝ) (x : ℝ) :
    hybridCDFProduct s r x ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => virtualCDF_nonneg (r i) x),
    Finset.prod_le_one₀ (fun i _ => virtualCDF_nonneg (r i) x) (fun _ _ => measureReal_le_one)⟩

/-- For a finite set `s`, curves `r i` concave and continuous on `[0, 1]` (`i ∈ s`), and reals
`u`, `γ > 1`, `2 + ∫ x in Ioc 1 u, (1 - hybridCDFProduct s r x) ≤ hybridP1Objective s r γ`. -/
theorem truncated_virtualObjective_le_hybrid {ι : Type*} (s : Finset ι) (r : ι → ℝ → ℝ)
    (u γ : ℝ) (hγ : 1 < γ) (hr : ∀ i ∈ s, ConcaveOn ℝ (Icc 0 1) (r i))
    (hcont : ∀ i ∈ s, ContinuousOn (r i) (Icc 0 1)) :
    2 + (∫ x in Ioc (1 : ℝ) u, (1 - hybridCDFProduct s r x)) ≤
      hybridP1Objective s r γ := by
  let F x := 1 - hybridCDFProduct s r x
  let G x := 1 - hybridCDFProduct s r x * Real.exp (-Q (max x γ))
  have hG : IntegrableOn G (Ioi 1) := integrableOn_hybridP1Integrand s r γ hr hcont
  have hF : IntegrableOn F (Ioc 1 u) := by
    have hm : Measurable F := measurable_const.sub
      (Finset.measurable_prod _ fun i _ => (virtualCDF_monotone (r i)).measurable)
    refine Measure.integrableOn_of_bounded (by simp [Real.volume_Ioc]) hm.aestronglyMeasurable
      (M := 1) (ae_of_all _ fun x => ?_)
    have hp := cdf_product_mem s r x
    change ‖1 - hybridCDFProduct s r x‖ ≤ 1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hp.2)]
    linarith only [hp.1]
  have he (x : ℝ) : Real.exp (-Q (max x γ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Q_pos (hγ.trans_le (le_max_right _ _))).le)
  have hFG (x : ℝ) : F x ≤ G x :=
    sub_le_sub_left (mul_le_of_le_one_right (cdf_product_mem s r x).1 (he x)) 1
  have h0 : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] G := ae_of_all _ fun x =>
    (sub_nonneg.mpr (cdf_product_mem s r x).2).trans (hFG x)
  have hsub : (Ioc (1 : ℝ) u) ⊆ Ioi 1 := Ioc_subset_Ioi_self
  have hle := (setIntegral_mono_on hF (hG.mono_set hsub) measurableSet_Ioc
    (fun x _ => hFG x)).trans (setIntegral_mono_set hG h0 (ae_of_all volume hsub))
  change 2 + (∫ x in Ioc (1 : ℝ) u, F x) ≤ 2 + ∫ x in Ioi (1 : ℝ), G x
  exact add_le_add_right hle 2

/- Apply the checked dilation and tail-loss bound to the actual curves, then
remove exactly the inactive factors. The input tail budgets are those of the
checked preprocessing loss result (Lemma 30 and the two potential bounds). -/
theorem discreteP1Objective_le_preprocessed_add {ι : Type*} {s t : Finset ι}
    {r : ι → ℝ → ℝ} {A B : ι → ℝ} {ε γ : ℝ} (hst : s ⊆ t)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ : 1 < γ)
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (r i))
    (hcont : ∀ i ∈ t, ContinuousOn (r i) (Icc 0 1))
    (hr0 : ∀ i ∈ t, 0 ≤ r i 0) (hr1 : ∀ i ∈ t, 0 ≤ r i 1)
    (ha1 : ∀ i ∈ t, virtualQuantile (r i) (1 + ε) < 1)
    (hdrop : ∀ i ∈ t, i ∉ s → let a := virtualQuantile (r i) (1 + ε)
      a = 0 ∨ r i a ≤ (1 + ε) * a)
    (h30₂ : ∀ i ∈ t, ∫ x in Ioi (2 : ℝ), (1 - virtualCDF (r i) x) ≤ A i)
    (hA : ∀ i ∈ t, 0 ≤ A i) (hpot₂ : ∑ i ∈ t, Real.log (1 + A i) ≤ R 2)
    (h30u : ∀ i ∈ t, ∫ x in Ioi (Rinv ε), (1 - virtualCDF (r i) x) ≤ B i)
    (hB : ∀ i ∈ t, 0 ≤ B i) (hpotu : ∑ i ∈ t, Real.log (1 + B i) ≤ ε) :
    let dil i := dilateCurve (r i) (1 + ε) (Rinv ε) (virtualQuantile (r i) (1 + ε))
    discreteP1Objective t r ≤ hybridP1Objective s dil γ + 5 * ε := by
  let dil i := dilateCurve (r i) (1 + ε) (Rinv ε) (virtualQuantile (r i) (1 + ε))
  have hc : 0 < 1 + ε := by linarith only [hε0]
  have hu := one_lt_Rinv hε0
  have hi (i : ι) (hi : i ∈ t) {v : ℝ} (hv : 0 ≤ v) :
      IntegrableOn (fun x => 1 - virtualCDF (r i) x) (Ioi v) := by
    refine ((integrableOn_virtualLaw_real_Ici (hr i hi) (hcont i hi)).mono_set
      (Ioi_subset_Ioi hv)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    change (virtualLaw (r i)).real (Ici x) = 1 - (virtualLaw (r i)).real (Iio x)
    rw [virtualLaw_real_Ici (hr i hi), virtualLaw_real_Iio (hr i hi), sub_sub_cancel]
  have hLoss := preprocessing_loss_dilateCurve t hε0 hε1 hr hr1 ha1
    (fun i hi' => hi i hi' (by norm_num)) h30₂ hA hpot₂
    (fun i hi' => hi i hi' (zero_lt_one.trans hu).le) h30u hB hpotu
  have hdropInt : (∫ x in Ioc (1 : ℝ) (Rinv ε), (1 - hybridCDFProduct t dil x)) =
      ∫ x in Ioc (1 : ℝ) (Rinv ε), (1 - hybridCDFProduct s dil x) := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    have he : hybridCDFProduct s dil x = hybridCDFProduct t dil x := by
      unfold hybridCDFProduct
      apply Finset.prod_subset hst
      intro i hi' hn
      exact virtualCDF_dilateCurve_eq_one_of_drop hc (hr i hi') (hcont i hi')
        (hr0 i hi') (hr1 i hi') hu.le (ha1 i hi') (hdrop i hi' hn) hx.1
    change 1 - hybridCDFProduct t dil x = 1 - hybridCDFProduct s dil x
    rw [he]
  change (∫ x in Ioi (1 : ℝ), (1 - hybridCDFProduct t r x)) -
    ∫ x in Ioc (1 : ℝ) (Rinv ε), (1 - hybridCDFProduct t dil x) ≤ 5 * ε at hLoss
  rw [hdropInt] at hLoss
  have hH := truncated_virtualObjective_le_hybrid s dil (Rinv ε) γ hγ
    (fun i hi' => concaveOn_dilateCurve hc (hr i (hst hi')))
    (fun i hi' => continuousOn_dilateCurve (hcont i (hst hi')))
  change discreteP1Objective t r ≤ hybridP1Objective s dil γ + 5 * ε
  unfold discreteP1Objective
  linarith only [hLoss, hH]

/- The loss bound combines with the actual terminal state of the heterogeneous pass.
`hprep` just identifies its initial curves; it supplies no objective comparison.
The retained set and its `GoodT` proof may come from the preprocessing adapter. -/
theorem discreteP1Objective_le_terminal_add {t : Finset ℕ} {r : ℕ → ℝ → ℝ}
    {A B vv : ℕ → ℝ} {ε δ Ds vs gs κ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (S : {S : SubStateT // GoodT vv δ S}) (hst : S.1.s ⊆ t)
    (hprep : ∀ i, S.1.rr i =
      dilateCurve (r i) (1 + ε) (Rinv ε) (virtualQuantile (r i) (1 + ε)))
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (r i))
    (hcont : ∀ i ∈ t, ContinuousOn (r i) (Icc 0 1))
    (hr0 : ∀ i ∈ t, 0 ≤ r i 0) (hr1 : ∀ i ∈ t, 0 ≤ r i 1)
    (ha1 : ∀ i ∈ t, virtualQuantile (r i) (1 + ε) < 1)
    (hdrop : ∀ i ∈ t, i ∉ S.1.s → let a := virtualQuantile (r i) (1 + ε)
      a = 0 ∨ r i a ≤ (1 + ε) * a)
    (h30₂ : ∀ i ∈ t, ∫ x in Ioi (2 : ℝ), (1 - virtualCDF (r i) x) ≤ A i)
    (hA : ∀ i ∈ t, 0 ≤ A i) (hpot₂ : ∑ i ∈ t, Real.log (1 + A i) ≤ R 2)
    (h30u : ∀ i ∈ t, ∫ x in Ioi (Rinv ε), (1 - virtualCDF (r i) x) ≤ B i)
    (hB : ∀ i ∈ t, 0 ≤ B i) (hpotu : ∑ i ∈ t, Real.log (1 + B i) ≤ ε)
    (hm : ObjectiveStepMargin vs gs κ δ Ds) (hDs : 0 < Ds)
    (hvs : ∀ i ∈ S.1.s, vs ≤ vv i) (hgs : S.1.γ ≤ gs)
    (hκ : κ ≤ ∏ i ∈ S.1.s, (1 - sellQuantile (S.1.rr i) (vv i))) :
    ∃ N : ℕ, let U := ((stepGT hDs)^[N] S).1
      U.s = ∅ ∧ (N : ℝ) ≤ potTotalT vv S.1 / Ds + S.1.s.card ∧
        R U.γ = R S.1.γ + potTotalT vv S.1 ∧
        discreteP1Objective t r ≤ contValue U.γ + 5 * ε := by
  have hLoss := discreteP1Objective_le_preprocessed_add hst hε0 hε1 S.2.2.2.1
    hr hcont hr0 hr1 ha1 hdrop h30₂ hA hpot₂ h30u hB hpotu
  have he := funext hprep
  change discreteP1Objective t r ≤ hybridP1Objective S.1.s
    (fun i => dilateCurve (r i) (1 + ε) (Rinv ε) (virtualQuantile (r i) (1 + ε))) S.1.γ +
      5 * ε at hLoss
  rw [← he] at hLoss
  obtain ⟨N, hN, hcount, hR, hobj⟩ := subroutine_terminal_objectiveT hm hDs S hvs hgs hκ
  exact ⟨N, hN, hcount, hR, hLoss.trans (add_le_add_left hobj (5 * ε))⟩

/- Apply the loss and terminal comparison to the checked preprocessing adapter.
The retained indices are exactly those with a positive cutoff and a strict chord.
The estimate uses the alternative share rule and concerns the virtual P1 integral. -/
theorem discreteP1Objective_le_prepared_terminal_add {s t : Finset ℕ} {r : ℕ → ℝ → ℝ}
    {A B : ℕ → ℝ} {ε Ds vs gs κ : ℝ} (hst : s ⊆ t) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hr : ∀ i ∈ t, ConcaveOn ℝ (Icc 0 1) (r i))
    (hcont : ∀ i ∈ t, ContinuousOn (r i) (Icc 0 1))
    (hr0 : ∀ i ∈ t, 0 ≤ r i 0) (hr1 : ∀ i ∈ t, 0 ≤ r i 1)
    (ha1 : ∀ i ∈ t, virtualQuantile (r i) (1 + ε) < 1)
    (hkeep : ∀ i ∈ t, i ∈ s ↔ 0 < virtualQuantile (r i) (1 + ε) ∧
      (1 + ε) * virtualQuantile (r i) (1 + ε) < r i (virtualQuantile (r i) (1 + ε)))
    (hs1 : ∀ i ∈ s, ∀ x > 1, sellQuantile (r i) x < 1)
    (hC2 : ∀ x > 1, ∑ i ∈ t, buyerPot (r i) x ≤ R x)
    (h30₂ : ∀ i ∈ t, ∫ x in Ioi (2 : ℝ), (1 - virtualCDF (r i) x) ≤ A i)
    (hA : ∀ i ∈ t, 0 ≤ A i) (hpot₂ : ∑ i ∈ t, Real.log (1 + A i) ≤ R 2)
    (h30u : ∀ i ∈ t, ∫ x in Ioi (Rinv ε), (1 - virtualCDF (r i) x) ≤ B i)
    (hB : ∀ i ∈ t, 0 ≤ B i) (hpotu : ∑ i ∈ t, Real.log (1 + B i) ≤ ε)
    (hm : ObjectiveStepMargin vs gs κ (slackParam ε (prepPot s r ε)) Ds) (hDs : 0 < Ds)
    (hvs : ∀ i ∈ s, vs ≤ segV (r i) (1 + ε) (Rinv ε))
    (hgs : (prepStateT s r ε).γ ≤ gs)
    (hκ : κ ≤ ∏ i ∈ s, (1 - sellQuantile (prepCurve (r i) ε)
      (segV (r i) (1 + ε) (Rinv ε)))) :
    ∃ N : ℕ, ∃ hG : GoodT (fun i => segV (r i) (1 + ε) (Rinv ε))
        (slackParam ε (prepPot s r ε)) (prepStateT s r ε),
      let U := ((stepGT hDs)^[N] ⟨prepStateT s r ε, hG⟩).1
      U.s = ∅ ∧
        R U.γ = R (prepStateT s r ε).γ +
          potTotalT (fun i => segV (r i) (1 + ε) (Rinv ε)) (prepStateT s r ε) ∧
        discreteP1Objective t r ≤ contValue U.γ + 5 * ε := by
  have hG := prep_goodT hst hε0 hε1 (fun i hi => hr i (hst hi))
    (fun i hi => hcont i (hst hi)) (fun i hi => hr0 i (hst hi)) (fun i hi => hr1 i (hst hi))
    hs1 hC2 (fun i hi => ((hkeep i (hst hi)).mp hi).1) (fun i hi => ha1 i (hst hi))
    (fun i hi => ((hkeep i (hst hi)).mp hi).2)
  have hdrop (i : ℕ) (hi : i ∈ t) (hn : i ∉ s) :
      virtualQuantile (r i) (1 + ε) = 0 ∨
        r i (virtualQuantile (r i) (1 + ε)) ≤ (1 + ε) * virtualQuantile (r i) (1 + ε) := by
    rcases eq_or_lt_of_le (virtualQuantile_nonneg (r := r i) (1 + ε)) with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr (not_lt.mp fun hstrict => hn ((hkeep i hi).mpr ⟨h0, hstrict⟩))
  obtain ⟨N, hN, _, hR, hobj⟩ := discreteP1Objective_le_terminal_add hε0 hε1
    ⟨prepStateT s r ε, hG⟩ hst (fun _ => rfl) hr hcont hr0 hr1 ha1 hdrop
    h30₂ hA hpot₂ h30u hB hpotu hm hDs hvs hgs hκ
  exact ⟨N, hG, hN, hR, hobj⟩

end MathlibExt.GameTheory.MechanismDesign.JQDiscreteContinuum
