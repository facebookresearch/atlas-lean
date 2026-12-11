/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Renewal.RewardRate
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Length bias of the interval covering an observation time -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace ProbabilityTheory.RenewalProcess

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Length of the renewal interval covering a time.**
At $s\ge0$, take the length of the gap starting at the last renewal at or before $s$, counting
from time zero. Negative times use the value at zero; on a path with infinitely many renewals
by the observation time, use the first gap.

Source: R. Gallager, *Discrete Stochastic Processes* (MIT 6.262, 2011),
[§4.4, Example 4.4.4, p. 170](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf#page=15),
for nonnegative observation times. -/
noncomputable def coveringLength (p : RenewalProcess P) (ω : Ω) (s : ℝ) : ℝ :=
  p.gap (PoissonProcess.count p.gap s.toNNReal ω) ω

-- The occupation integral is computed on the actual path, including the unfinished interval.
private lemma occupation_path (p : RenewalProcess P) (ω : Ω) (h : ℝ → ℝ) (t : ℝ≥0)
    (hd : Tendsto (fun n ↦ PoissonProcess.arrivalTime p.gap n ω) atTop atTop) :
    let S := fun n ↦ PoissonProcess.arrivalTime p.gap n ω
    let n := PoissonProcess.count p.gap t ω
    let g := fun s ↦ h (p.coveringLength ω s)
    IntegrableOn g (Ico 0 (t : ℝ)) ∧
      (∫ s in Ico 0 (t : ℝ), g s) = (∑ j ∈ Finset.range n, p.gap j ω * h (p.gap j ω)) +
        ((t : ℝ) - S n) * h (p.gap n ω) := by
  intro S n g
  have hz : S 0 = 0 := by simp [S]
  have hm : Monotone S := PoissonProcess.arrivalTime_mono _ _ (p.gap_nonneg · ω)
  have hnn (j) : 0 ≤ S j := hz ▸ hm (Nat.zero_le j)
  have hseg (j : ℕ) {u : ℝ} (hu : S j ≤ u) (hv : u ≤ S (j + 1)) :
      IntegrableOn g (Ico (S j) u) ∧
      (∫ s in Ico (S j) u, g s) = (u - S j) * h (p.gap j ω) := by
    have he : EqOn g (fun _ ↦ h (p.gap j ω)) (Ico (S j) u) := by
      intro s hs
      have hc : PoissonProcess.count p.gap s.toNNReal ω = j := by
        apply PoissonProcess.count_of_gap _ _ _ (p.gap_nonneg · ω)
        rw [Real.coe_toNNReal _ ((hnn j).trans hs.1)]; exact ⟨hs.1, hs.2.trans_le hv⟩
      simp only [g, coveringLength, hc]
    refine ⟨(integrableOn_congr_fun he measurableSet_Ico).mpr (integrableOn_const ?_), ?_⟩
    · simp [Real.volume_Ico]
    · rw [setIntegral_congr_fun measurableSet_Ico he, setIntegral_const, Real.volume_real_Ico,
        max_eq_left (sub_nonneg.mpr hu), smul_eq_mul]
  have dis (a b c : ℝ) : Disjoint (Ico a b) (Ico b c) :=
    disjoint_left.mpr fun _ hx hy ↦ (not_lt_of_ge hy.1) hx.2
  have hfull (j) : IntegrableOn g (Ico 0 (S j)) ∧
      (∫ s in Ico 0 (S j), g s) = ∑ i ∈ Finset.range j, p.gap i ω * h (p.gap i ω) := by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      have hab := hm (Nat.le_succ j)
      have ha := hseg j hab le_rfl
      rw [← Ico_union_Ico_eq_Ico (hnn j) hab]
      refine ⟨ih.1.union ha.1, ?_⟩
      rw [setIntegral_union (dis ..) measurableSet_Ico ih.1 ha.1, ih.2, ha.2, Finset.sum_range_succ]
      simp [S, PoissonProcess.arrivalTime_succ]
  obtain ⟨j, _, hj⟩ := hd.exists_le_lt_succ (a := 0) (x := (t : ℝ)) (by simp)
  have hn : n = j := PoissonProcess.count_of_gap _ _ _ (p.gap_nonneg · ω) _ hj
  rw [hn, ← Ico_union_Ico_eq_Ico (hnn j) hj.1]
  have hc := hseg j hj.1 hj.2.le
  exact ⟨(hfull j).1.union hc.1,
    (setIntegral_union (dis ..) measurableSet_Ico (hfull j).1 hc.1).trans
      (congrArg₂ (· + ·) (hfull j).2 hc.2)⟩

private lemma occupation_rate (p : RenewalProcess P) (hp : p.IsPositiveRecurrent)
    (h : ℝ → ℝ) (hm : Measurable h) (hi : Integrable (fun ω ↦ p.gap 0 ω * h (p.gap 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (∫ s in Ico 0 (t : ℝ), h (p.coveringLength ω s)) / t)
      atTop (𝓝 ((∫ ω, p.gap 0 ω * h (p.gap 0 ω) ∂P) / ∫ ω, p.gap 0 ω ∂P)) := by
  let R n ω := p.gap n ω * h (p.gap n ω)
  let l (t : ℝ≥0) ω :=
    let n := PoissonProcess.count p.gap t ω
    ((t : ℝ) - PoissonProcess.arrivalTime p.gap n ω) * h (p.gap n ω)
  have hpair : Measurable (fun x : ℝ ↦ (x, x * h x)) := by fun_prop
  have hpart : ∀ᵐ ω ∂P, ∀ t, |l t ω| ≤ |R (PoissonProcess.count p.gap t ω) ω| := by
    filter_upwards [p.ae_tendsto_arrivalTime] with ω hd t
    obtain ⟨j, _, hj⟩ := hd.exists_le_lt_succ (a := 0) (x := (t : ℝ)) (by simp)
    simp only [l, R, PoissonProcess.count_of_gap _ _ _ (p.gap_nonneg · ω) _ hj, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hj.1), abs_of_nonneg (p.gap_nonneg j ω)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    linarith [PoissonProcess.arrivalTime_succ p.gap j ω, hj.2]
  have hh := (p.ae_tendsto_reward_div hp R (p.indep_gap.comp (fun _ x ↦ (x, x * h x))
    (fun _ ↦ hpair)) (fun n ↦ (p.identDistrib_gap n).comp hpair) hi l hpart).1
  filter_upwards [hh, p.ae_tendsto_arrivalTime] with ω hw hd
  exact hw.congr fun t ↦ congrArg (· / (t : ℝ)) (occupation_path p ω h t hd).2.symm

private lemma infinite_average (p : RenewalProcess P) (hp : p.IsPositiveRecurrent)
    (hsq : ¬ Integrable (fun ω ↦ p.gap 0 ω ^ 2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (∫ s in Ico 0 (t : ℝ), p.coveringLength ω s) / t)
      atTop atTop := by
  let X := p.gap 0
  let m := ∫ ω, X ω ∂P
  have hx := p.isPositiveRecurrent_iff_integrable.mp hp
  have hm : 0 < m := ENNReal.ofReal_pos.mp (p.meanGap_eq_of_integrable hx ▸ p.meanGap_pos)
  let f := fun (n : ℕ) ω ↦ X ω * min (X ω) n
  have hf₀ (n : ℕ) (ω) : 0 ≤ f n ω := mul_nonneg (p.gap_nonneg 0 ω)
    (le_min (p.gap_nonneg 0 ω) (Nat.cast_nonneg n))
  have hmeas : Measurable X := p.measurable_gap 0
  have hf (n : ℕ) : Integrable (f n) P := by
    apply (hx.mul_const (n : ℝ)).mono' (by dsimp [f]; fun_prop)
    exact ae_of_all _ fun ω ↦ (Real.norm_of_nonneg (hf₀ n ω)).le.trans
      (mul_le_mul_of_nonneg_left (min_le_right ..) (p.gap_nonneg 0 ω))
  have hs : (⨆ n, ENNReal.ofReal (∫ ω, f n ω ∂P)) = ⊤ := by
    simp_rw [ofReal_integral_eq_lintegral_ofReal (hf _) (ae_of_all _ (hf₀ _))]
    have mono : Monotone (fun n ω ↦ ENNReal.ofReal (f n ω)) := fun i j hij ω ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (min_le_min_left _ (Nat.cast_le.mpr hij)) (p.gap_nonneg 0 ω))
    rw [← lintegral_iSup (f := fun n ω ↦ ENNReal.ofReal (f n ω))
      (fun n ↦ (hmeas.mul (hmeas.min measurable_const)).ennreal_ofReal) mono]
    have sup (ω) : (⨆ n, ENNReal.ofReal (f n ω)) = ENNReal.ofReal (X ω ^ 2) := by
      obtain ⟨n, hn⟩ := exists_nat_ge (X ω)
      refine le_antisymm (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (p.gap_nonneg 0 ω)).trans_eq (sq _).symm
      · simpa only [f, min_eq_left hn, sq] using le_iSup (fun k ↦ ENNReal.ofReal (f k ω)) n
    simp_rw [sup]; by_contra he
    exact hsq ⟨(hmeas.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all P fun ω ↦ sq_nonneg (X ω))).mpr
        (lt_top_iff_ne_top.mpr he)⟩
  have htrunc (n : ℕ) := occupation_rate p hp (fun x ↦ min x (n : ℝ)) (by fun_prop) (hf n)
  filter_upwards [ae_all_iff.mpr htrunc, p.ae_tendsto_arrivalTime] with ω hω hd
  apply tendsto_atTop.mpr; intro b
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp (hs ▸ ENNReal.ofReal_lt_top (r := b * m))
  have hb : b < (∫ ω, f n ω ∂P) / m := (lt_div_iff₀ hm).mpr (lt_of_not_ge
    (fun h ↦ hn.not_ge (ENNReal.ofReal_le_ofReal h)))
  filter_upwards [(hω n).eventually (eventually_gt_nhds hb)] with t ht
  apply ht.le.trans (div_le_div_of_nonneg_right _ t.2)
  exact setIntegral_mono_on (occupation_path p ω (fun x ↦ min x (n : ℝ)) t hd).1
    (occupation_path p ω id t hd).1 measurableSet_Ico (fun _ _ ↦ min_le_left ..)

/-- **Time-average inspection paradox for renewal intervals.**
In an ordinary renewal process, let the iid gaps $X$ be almost surely strictly positive with
finite mean $m$. Let $L(s)$ be the length of the interval covering $s$.
The length-biased law $G$ weights the gap law by $X/m$. At every fixed real $x$, the fraction of
time with $L(s)\le x$ tends almost surely to $G((-\infty,x])=E[X\mathbf{1}_{\{X\le x\}}]/m$.
If the second moment is finite, the time average of $L$ tends almost surely to the mean of $G$,
namely $E[X^2]/m\ge m$, with equality exactly for almost surely constant gaps. For infinite
second moment the time average diverges to infinity almost surely.

Source: R. Gallager, *Discrete Stochastic Processes* (MIT 6.262, 2011),
[§4.4, Example 4.4.4, (4.17), and Theorem 4.4.1, pp. 170–171](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf#page=15),
for the duration average and the time-average reward law. The length-biased occupation limit,
the equality case and the divergence for an infinite second moment are not stated in the source
and are proved here. -/
theorem inspection_paradox (p : RenewalProcess P) (hpos : ∀ᵐ ω ∂P, 0 < p.gap 0 ω)
    (hX : Integrable (p.gap 0) P) :
    let X := p.gap 0
    let m := ∫ ω, X ω ∂P
    let G := (P.withDensity (fun ω ↦ ENNReal.ofReal (X ω / m))).map X
    let A := fun (ω : Ω) (t : ℝ≥0) ↦ (∫ s in Ico 0 (t : ℝ), p.coveringLength ω s) / t
    let q := (∫ ω, X ω ^ 2 ∂P) / m
    IsProbabilityMeasure G ∧
      (∀ x : ℝ, G.real (Iic x) = (∫ ω in X ⁻¹' Iic x, X ω ∂P) / m ∧
        ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
          (∫ s in Ico 0 (t : ℝ), if p.coveringLength ω s ≤ x then (1 : ℝ) else 0) / t)
          atTop (𝓝 (G.real (Iic x)))) ∧
      (Integrable (fun ω ↦ X ω ^ 2) P →
        (∀ᵐ ω ∂P, Tendsto (A ω) atTop (𝓝 q)) ∧ (∫ u, u ∂G) = q ∧ m ≤ q ∧
          (q = m ↔ X =ᵐ[P] fun _ ↦ m)) ∧
      (¬ Integrable (fun ω ↦ X ω ^ 2) P → ∀ᵐ ω ∂P, Tendsto (A ω) atTop atTop) := by
  intro X m G A q
  have hp := p.isPositiveRecurrent_iff_integrable.mpr hX
  have hXm : Measurable X := p.measurable_gap 0
  have hm : 0 < m := by
    apply (integral_pos_iff_support_of_nonneg (p.gap_nonneg 0) hX).mpr
    have hfull : P (Function.support X) = 1 :=
      (mem_ae_iff_prob_eq_one ((measurableSet_eq_fun hXm (measurable_const (a := 0))).compl)).mp
        (hpos.mono fun _ h ↦ h.ne')
    rw [hfull]; exact zero_lt_one
  have mass (s : Set ℝ) (hs : MeasurableSet s) :
      G s = ENNReal.ofReal ((∫ ω in X ⁻¹' s, X ω ∂P) / m) := by
    dsimp only [G]; rw [Measure.map_apply hXm hs, withDensity_apply _ (hXm hs),
      ← ofReal_integral_eq_lintegral_ofReal ((hX.div_const m).integrableOn)
        (ae_of_all _ fun ω ↦ div_nonneg (p.gap_nonneg 0 ω) hm.le), integral_div]
  refine ⟨⟨by rw [mass _ MeasurableSet.univ, preimage_univ, setIntegral_univ,
    show (∫ ω, X ω ∂P) = m from rfl, div_self hm.ne', ENNReal.ofReal_one]⟩,
    ?_, ?_, infinite_average p hp⟩
  · intro x
    have hG : G.real (Iic x) = (∫ ω in X ⁻¹' Iic x, X ω ∂P) / m := by
      rw [Measure.real, mass _ measurableSet_Iic, ENNReal.toReal_ofReal
        (div_nonneg (integral_nonneg (p.gap_nonneg 0)) hm.le)]
    refine ⟨hG, ?_⟩
    let h (u : ℝ) := if u ≤ x then (1 : ℝ) else 0
    have he : (fun ω ↦ X ω * h (X ω)) = (X ⁻¹' Iic x).indicator X := by
      funext ω; by_cases hω : X ω ≤ x <;> simp [h, Set.indicator, hω]
    have hi : Integrable (fun ω ↦ X ω * h (X ω)) P := he ▸ hX.indicator (hXm measurableSet_Iic)
    have hh := occupation_rate p hp h
      (Measurable.ite measurableSet_Iic measurable_const measurable_const) hi
    change ∀ᵐ ω ∂P, Tendsto _ _ (𝓝 ((∫ ω, X ω * h (X ω) ∂P) / m)) at hh
    rw [he, integral_indicator (hXm measurableSet_Iic)] at hh; rwa [hG]
  · intro hs
    have hh := occupation_rate p hp id measurable_id (by simpa [pow_two, X] using hs)
    have hav : ∀ᵐ ω ∂P, Tendsto (A ω) atTop (𝓝 q) := by simpa [A, q, X, m, pow_two] using hh
    have hg : (∫ u, u ∂G) = q := by
      dsimp only [G]
      rw [integral_map (f := fun u : ℝ ↦ u) hXm.aemeasurable aestronglyMeasurable_id,
        integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      calc _ = ∫ ω, X ω ^ 2 / m ∂P := by
             apply integral_congr_ae; filter_upwards with ω
             change (ENNReal.ofReal (X ω / m)).toReal * X ω = _
             rw [ENNReal.toReal_ofReal (div_nonneg (p.gap_nonneg 0 ω) hm.le)]; ring
           _ = q := integral_div ..
    have hLp := (memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).mpr hs
    have hv : variance X P = (∫ ω, X ω ^ 2 ∂P) - m ^ 2 := variance_eq_sub hLp
    have h0 := variance_nonneg X P
    refine ⟨hav, hg, (le_div_iff₀ hm).mpr (by nlinarith), ?_⟩
    dsimp only [q]; rw [div_eq_iff hm.ne']
    have hev : variance X P = 0 ↔ X =ᵐ[P] fun _ ↦ m := by
      rw [variance, ENNReal.toReal_eq_zero_iff, or_iff_left hLp.evariance_ne_top,
        evariance_eq_zero_iff hXm.aemeasurable]
    rw [← hev, hv]; constructor <;> intro hh <;> nlinarith

end ProbabilityTheory.RenewalProcess
