/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.OrnsteinUhlenbeckDynkin
public import Mathlib.Probability.Process.HittingTime
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact

/-!
# Mean first-passage time of the Ornstein–Uhlenbeck process

Let `X` be an Ornstein–Uhlenbeck process started at `0` with continuous paths, and let `T` be the
first time `x₀ e^{-θt} + X t` reaches a level `y > x₀`.
`ProbabilityTheory.IsOrnsteinUhlenbeckFromZero.integral_hittingAfter` is the verification
theorem: if `F` is twice differentiable with `F''` continuous, solves `ouGen θ σ F' F'' = -1` on
`(-∞, y]` with `F y = 0` and `F ≥ 0` there, and `F`, `F'`, `F''` have at most exponential growth
on `(-∞, y]`, then `T` is finite almost surely, integrable, and `E[T] = F x₀`.

## Implementation notes

The proof replaces `F` above `y + 1` by a smooth cutoff, so that Dynkin's martingale
(`ProbabilityTheory.IsOrnsteinUhlenbeckFromZero.martingale_dynkin`) applies, stops it at `T ∧ n`
with the continuous-time optional stopping theorem, and lets `n → ∞`. A process with continuous
paths is first replaced by a modification with measurable coordinates that agrees with it at all
times off a null set, which leaves `T` unchanged almost surely.
-/

@[expose] public section

open MeasureTheory Filter Topology Real Set ProbabilityTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory.OrnsteinUhlenbeck

section Cutoff

variable {F F' F'' : ℝ → ℝ} {y : ℝ}

private noncomputable def cut (y : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ := smoothTransition (y + 2 - x) * F x

private lemma cut_eq {x : ℝ} (hx : x ≤ y + 1) : cut y F x = F x := by
  simp [cut, smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ y + 2 - x)]

private lemma cut_eventuallyEq {x : ℝ} (hx : x < y + 1) : cut y F =ᶠ[𝓝 x] F := by
  filter_upwards [gt_mem_nhds hx] with z hz using cut_eq hz.le

private lemma cut_eventuallyEq_zero {x : ℝ} (hx : y + 2 < x) : cut y F =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [lt_mem_nhds hx] with z hz
  simp [cut, smoothTransition.zero_of_nonpos (by linarith : y + 2 - z ≤ 0)]

private lemma contDiff_two_of_hasDerivAt (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF' : ∀ x, HasDerivAt F' (F'' x) x) (hF''c : Continuous F'') : ContDiff ℝ 2 F := by
  have hd : deriv F = F' := funext fun x => (hF x).deriv
  have hd' : deriv F' = F'' := funext fun x => (hF' x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hF x).differentiableAt, by simp, ?_⟩
  rw [hd, contDiff_one_iff_deriv, hd']
  exact ⟨fun x => (hF' x).differentiableAt, hF''c⟩

private lemma contDiff_cut (hF : ContDiff ℝ 2 F) : ContDiff ℝ 2 (cut y F) :=
  (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul hF

private lemma deriv_cut_eq (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    {x : ℝ} (hx : x < y + 1) :
    deriv (cut y F) x = F' x ∧ deriv (deriv (cut y F)) x = F'' x := by
  have h1 := cut_eventuallyEq (F := F) hx
  have hd : deriv F = F' := funext fun x => (hF x).deriv
  refine ⟨by rw [h1.deriv_eq, hd], ?_⟩
  have h2 : deriv (cut y F) =ᶠ[𝓝 x] F' := by
    filter_upwards [h1.deriv] with z hz
    rw [hz, hd]
  rw [h2.deriv_eq, (hF' x).deriv]

private lemma deriv_cut_eq_zero {x : ℝ} (hx : y + 2 < x) :
    cut y F x = 0 ∧ deriv (cut y F) x = 0 ∧ deriv (deriv (cut y F)) x = 0 := by
  have h1 := cut_eventuallyEq_zero (F := F) hx
  have h2 : deriv (cut y F) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h1.deriv] with z hz
    rw [hz]; simp
  exact ⟨h1.eq_of_nhds, by rw [h1.deriv_eq]; simp, by rw [h2.deriv_eq]; simp⟩

private lemma cut_bounds (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF''c : Continuous F'') {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hb : ∀ x ≤ y, |F x| ≤ C * exp (K * |x|)) (hb' : ∀ x ≤ y, |F' x| ≤ C * exp (K * |x|))
    (hb'' : ∀ x ≤ y, |F'' x| ≤ C * exp (K * |x|)) :
    ∃ C' : ℝ, (∀ x, |cut y F x| ≤ C' * exp (K * |x|)) ∧
      (∀ x, |deriv (cut y F) x| ≤ C' * exp (K * |x|)) ∧
      (∀ x, |deriv (deriv (cut y F)) x| ≤ C' * exp (K * |x|)) := by
  have hc2 := contDiff_cut (y := y) (contDiff_two_of_hasDerivAt hF hF' hF''c)
  have hc0 : Continuous (cut y F) := hc2.continuous
  have hc1 : Continuous (deriv (cut y F)) := hc2.continuous_deriv (by norm_num)
  have hc1' : ContDiff ℝ 1 (deriv (cut y F)) := by
    have := (contDiff_succ_iff_deriv (n := 1) (f := cut y F)).1 hc2
    exact this.2.2
  have hcc : Continuous (deriv (deriv (cut y F))) := hc1'.continuous_deriv le_rfl
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := y) (b := y + 3)).exists_bound_of_continuousOn
    hc0.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := y) (b := y + 3)).exists_bound_of_continuousOn
    hc1.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := y) (b := y + 3)).exists_bound_of_continuousOn
    hcc.continuousOn
  refine ⟨C + |M0| + |M1| + |M2|, ?_, ?_, ?_⟩ <;> intro x <;>
    have he : 1 ≤ exp (K * |x|) := one_le_exp (by positivity) <;>
    have := abs_nonneg M0 <;> have := abs_nonneg M1 <;> have := abs_nonneg M2
  · rcases le_or_gt x y with hxy | hxy
    · rw [cut_eq (by linarith)]
      nlinarith [hb x hxy, exp_pos (K * |x|)]
    rcases le_or_gt x (y + 3) with hx3 | hx3
    · have := hM0 x ⟨hxy.le, hx3⟩
      rw [Real.norm_eq_abs] at this
      nlinarith [le_abs_self M0, exp_pos (K * |x|)]
    · rw [(deriv_cut_eq_zero (F := F) (by linarith)).1, abs_zero]; positivity
  · rcases le_or_gt x y with hxy | hxy
    · rw [(deriv_cut_eq hF hF' (by linarith)).1]
      nlinarith [hb' x hxy, exp_pos (K * |x|)]
    rcases le_or_gt x (y + 3) with hx3 | hx3
    · have := hM1 x ⟨hxy.le, hx3⟩
      rw [Real.norm_eq_abs] at this
      nlinarith [le_abs_self M1, exp_pos (K * |x|)]
    · rw [(deriv_cut_eq_zero (F := F) (by linarith)).2.1, abs_zero]; positivity
  · rcases le_or_gt x y with hxy | hxy
    · rw [(deriv_cut_eq hF hF' (by linarith)).2]
      nlinarith [hb'' x hxy, exp_pos (K * |x|)]
    rcases le_or_gt x (y + 3) with hx3 | hx3
    · have := hM2 x ⟨hxy.le, hx3⟩
      rw [Real.norm_eq_abs] at this
      nlinarith [le_abs_self M2, exp_pos (K * |x|)]
    · rw [(deriv_cut_eq_zero (F := F) (by linarith)).2.2, abs_zero]; positivity

end Cutoff

-- The closed-set hitting lemmas below are copies of private lemmas of
-- `Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival`. The general criterion is the
-- planned page af_22a6c0e721abd4fd2b8a424a, "Hitting times of closed sets by continuous adapted
-- processes are stopping times", so they stay private here too.
section HittingClosed

open Metric

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [ConditionallyCompleteLinearOrder ι]
  [TopologicalSpace ι] [OrderTopology ι] [PseudoEMetricSpace E] {u : ι → Ω → E} {C : Set E}
  {n : ι} {ω : Ω}

-- A finite hitting time of a closed set by a continuous path is attained.
private theorem hittingAfter_mem_of_isClosed (hu : Continuous fun i => u i ω) (hC : IsClosed C)
    (h : hittingAfter u C n ω ≠ ⊤) : u (hittingAfter u C n ω).untopA ω ∈ C := by
  classical
  have hex : ∃ j, n ≤ j ∧ u j ω ∈ C := by
    by_contra hno
    push Not at hno
    exact h (hittingAfter_eq_top_iff.2 hno)
  have hS : IsClosed {i | n ≤ i ∧ u i ω ∈ C} := isClosed_Ici.inter (hC.preimage hu)
  have hmem := hS.csInf_mem hex ⟨n, fun _ hj => hj.1⟩
  rw [hittingAfter, ite_eq_left hex]
  simpa only [WithTop.untopA, WithTop.untopD_coe] using hmem.2

-- The hitting time of a closed set by a continuous path is at most `t` exactly when the path is
-- in the set at some time of `[n, t]`.
private theorem hittingAfter_le_iff_of_isClosed (hu : Continuous fun i => u i ω) (hC : IsClosed C)
    {t : ι} : hittingAfter u C n ω ≤ t ↔ ∃ j ∈ Icc n t, u j ω ∈ C := by
  constructor
  · intro h
    have htop : hittingAfter u C n ω ≠ ⊤ := fun h' => by simp [h'] at h
    have hle := le_hittingAfter (u := u) (s := C) (n := n) ω
    refine ⟨(hittingAfter u C n ω).untopA, ?_, hittingAfter_mem_of_isClosed hu hC htop⟩
    lift hittingAfter u C n ω to ι using htop with i' hi'
    simp only [WithTop.untopA, WithTop.untopD_coe]
    exact ⟨mod_cast hle, mod_cast h⟩
  · rintro ⟨j, hj, hjC⟩
    exact (hittingAfter_le_of_mem hj.1 hjC).trans (mod_cast hj.2)

-- The first visit of a continuous adapted process to a closed set is a stopping time, for every
-- filtration. For `n ≤ t`, the path is in `C` during `[n, t]` exactly when, for every `k`, it is
-- within `1 / (k + 1)` of `C` at `t` or at a point in `[n, t]` of a countable dense set: one
-- direction uses the continuity of the path at a visiting time, the other the minimum of
-- `i ↦ infEDist (u i) C` on the compact interval `[n, t]`.
private theorem isStoppingTime_hittingAfter_of_isClosed [DenselyOrdered ι]
    [TopologicalSpace.SeparableSpace ι] [MeasurableSpace E] [OpensMeasurableSpace E]
    {ℱ : Filtration ι m} (hu : Adapted ℱ u) (hcont : ∀ ω, Continuous fun i => u i ω)
    (hC : IsClosed C) (n : ι) : IsStoppingTime ℱ (hittingAfter u C n) := by
  intro t
  by_cases hnt : n ≤ t
  swap
  · have hempty : {ω | hittingAfter u C n ω ≤ t} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      exact hnt (mod_cast (le_hittingAfter (u := u) (s := C) (n := n) ω).trans h)
    rw [hempty]
    exact @MeasurableSet.empty _ (ℱ t)
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  set D' : Set ι := insert t (D ∩ Icc n t) with hD'
  have hD'c : D'.Countable := (hDc.mono inter_subset_left).insert t
  have hD'sub : D' ⊆ Icc n t := by
    rintro q (rfl | hq)
    · exact ⟨hnt, le_rfl⟩
    · exact hq.2
  have heq : {ω | hittingAfter u C n ω ≤ t} =
      ⋂ k : ℕ, ⋃ q ∈ D', {ω | u q ω ∈ thickening (1 / ((k : ℝ) + 1)) C} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]
    rw [hittingAfter_le_iff_of_isClosed (hcont ω) hC]
    constructor
    · rintro ⟨j, hj, hjC⟩ k
      have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hW : IsOpen {i | u i ω ∈ thickening (1 / ((k : ℝ) + 1)) C} :=
        isOpen_thickening.preimage (hcont ω)
      have hjW : u j ω ∈ thickening (1 / ((k : ℝ) + 1)) C := self_subset_thickening hε C hjC
      rcases eq_or_lt_of_le hj.2 with hjt | hjt
      · exact ⟨t, mem_insert t _, hjt ▸ hjW⟩
      · obtain ⟨b, hjb, hb⟩ := exists_Ico_subset_of_mem_nhds (hW.mem_nhds hjW) ⟨t, hjt⟩
        obtain ⟨q, hqD, hq⟩ := hDd.exists_between (lt_min hjb hjt)
        refine ⟨q, mem_insert_of_mem t ⟨hqD, hj.1.trans hq.1.le, hq.2.le.trans
          (min_le_right _ _)⟩, hb ⟨hq.1.le, hq.2.trans_le (min_le_left _ _)⟩⟩
    · intro h
      have hφ : Continuous fun i => infEDist (u i ω) C := continuous_infEDist.comp (hcont ω)
      obtain ⟨j, hj, hmin⟩ := (isCompact_Icc (a := n) (b := t)).exists_isMinOn
        ⟨n, le_rfl, hnt⟩ hφ.continuousOn
      refine ⟨j, hj, ?_⟩
      have hzero : infEDist (u j ω) C = 0 := by
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) bot_le
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hε)
        obtain ⟨q, hqD, hq⟩ := h k
        have h1 : infEDist (u j ω) C ≤ infEDist (u q ω) C := hmin (hD'sub hqD)
        have h2 : infEDist (u q ω) C < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
          mem_thickening_iff_infEDist_lt.1 hq
        have h3 : ENNReal.ofReal (1 / ((k : ℝ) + 1)) ≤ (ε : ENNReal) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hk.le
        rw [zero_add]
        exact (h1.trans h2.le).trans h3
      rw [← hC.closure_eq]
      exact mem_closure_iff_infEDist_zero.2 hzero
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.biUnion hD'c fun q hq => ?_
  exact ℱ.mono (hD'sub hq).2 _ ((hu q) isOpen_thickening.measurableSet)

end HittingClosed

-- Two optional-stopping helpers, copied from private lemmas of
-- `Domains.Biology.PopulationGenetics.Diffusion.NeutralFirstArrival`.
section Stopping

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale

-- A bounded stopped value of a continuous martingale is integrable.
private theorem integrable_stoppedValue (hM : Martingale M ℱ μ)
    (hcont : ∀ ω, Continuous fun t => M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {n : ℝ≥0} (hτn : ∀ ω, τ ω ≤ n) : Integrable (stoppedValue M τ) μ :=
  integrable_condExp.congr
    (stoppedValue_ae_eq_condExp_of_le_of_continuous hM hcont hτ hτ le_rfl hτn).symm

-- Optional stopping, integrated over an event of `ℱ s` on which `τ ≥ s`.
private theorem setIntegral_stoppedValue_eq (hM : Martingale M ℱ μ)
    (hcont : ∀ ω, Continuous fun t => M t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {s n : ℝ≥0} (hsn : s ≤ n) (hτn : ∀ ω, τ ω ≤ n) {B : Set Ω} (hB : MeasurableSet[ℱ s] B)
    (hBτ : ∀ ω ∈ B, (s : WithTop ℝ≥0) ≤ τ ω) :
    ∫ ω in B, stoppedValue M τ ω ∂μ = ∫ ω in B, M s ω ∂μ := by
  have hτ' : IsStoppingTime ℱ fun ω => max (τ ω) s := hτ.max_const s
  have hτ'n : ∀ ω, max (τ ω) (s : WithTop ℝ≥0) ≤ n := fun ω => max_le (hτn ω) (mod_cast hsn)
  have hOS := stoppedValue_ae_eq_condExp_of_le_of_continuous hM hcont (isStoppingTime_const ℱ s)
    hτ' (fun ω => le_max_right _ _) hτ'n
  rw [IsStoppingTime.measurableSpace_const] at hOS
  have hm : ℱ s ≤ mΩ := ℱ.le s
  have hint := integrable_stoppedValue hM hcont hτ' hτ'n
  have hBm : MeasurableSet B := hm _ hB
  calc ∫ ω in B, stoppedValue M τ ω ∂μ
      = ∫ ω in B, stoppedValue M (fun ω => max (τ ω) s) ω ∂μ := by
        refine setIntegral_congr_fun hBm fun ω hω => ?_
        simp only [stoppedValue, max_eq_left (hBτ ω hω)]
    _ = ∫ ω in B, (μ[stoppedValue M (fun ω => max (τ ω) s) | ℱ s]) ω ∂μ :=
        (setIntegral_condExp hm hint hB).symm
    _ = ∫ ω in B, M s ω ∂μ := by
        refine setIntegral_congr_ae hBm (hOS.mono fun ω h _ => ?_)
        rw [← h]
        simp only [stoppedValue, WithTop.untopA, WithTop.untopD_coe]

end Stopping

section Passage

variable {Ω : Type*} {Z : ℝ≥0 → Ω → ℝ} {ω : Ω} {y : ℝ}

-- Up to its first passage above `y`, a continuous path started below `y` stays at most `y`.
private lemma le_of_le_hittingAfter (hcont : Continuous fun t => Z t ω) (h0 : Z 0 ω < y)
    {r : ℝ≥0} (hr : (r : WithTop ℝ≥0) ≤ hittingAfter Z (Ici y) 0 ω) : Z r ω ≤ y := by
  by_contra hgt
  have hgt : y < Z r ω := lt_of_not_ge hgt
  obtain ⟨s, hs, hsy⟩ : ∃ s ∈ Icc 0 r, Z s ω = y :=
    intermediate_value_Icc (zero_le (a := r)) hcont.continuousOn ⟨h0.le, hgt.le⟩
  have hsr : s < r := lt_of_le_of_ne hs.2 fun h => by rw [h] at hsy; linarith
  have hle : hittingAfter Z (Ici y) 0 ω ≤ s :=
    hittingAfter_le_of_mem (zero_le (a := s)) (mem_Ici.2 hsy.ge)
  exact absurd (hr.trans hle) (not_le.2 (mod_cast hsr))

-- At a finite first passage, the path is at `y`.
private lemma apply_hittingAfter_eq (hcont : Continuous fun t => Z t ω) (h0 : Z 0 ω < y)
    (h : hittingAfter Z (Ici y) 0 ω ≠ ⊤) : Z (hittingAfter Z (Ici y) 0 ω).untopA ω = y := by
  refine le_antisymm (le_of_le_hittingAfter hcont h0 ?_)
    (hittingAfter_mem_of_isClosed hcont isClosed_Ici h)
  rw [WithTop.untopA_eq_untop h, WithTop.coe_untop]

end Passage

section Core

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale

-- Dynkin's identity along `T ∧ n`, for a cutoff of `F`.
private lemma dynkin_min (hσ : σ ≠ 0) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckFromZero θ σ X P) (hm : ∀ t, StronglyMeasurable (X t))
    (hcont : ∀ ω, Continuous fun t => X t ω) {x₀ y : ℝ} (hxy : x₀ < y)
    {F F' F'' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF''c : Continuous F'') {C K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x ≤ y, |F x| ≤ C * exp (K * |x|)) (hb' : ∀ x ≤ y, |F' x| ≤ C * exp (K * |x|))
    (hb'' : ∀ x ≤ y, |F'' x| ≤ C * exp (K * |x|))
    (hgen : ∀ x ≤ y, ouGen θ σ F' F'' x = -1) (n : ℕ) :
    let Z : ℝ≥0 → Ω → ℝ := fun t ω => x₀ * exp (-θ * t) + X t ω
    let τ : Ω → WithTop ℝ≥0 := fun ω => min (hittingAfter Z (Ici y) 0 ω) ((n : ℝ≥0) : WithTop ℝ≥0)
    IsStoppingTime (Filtration.natural X hm) (hittingAfter Z (Ici y) 0) ∧
    Integrable (fun ω => F (Z (τ ω).untopA ω)) P ∧
      Integrable (fun ω => ((τ ω).untopA : ℝ)) P ∧
      (∀ᵐ ω ∂P, Z (τ ω).untopA ω ≤ y) ∧
      ∫ ω, F (Z (τ ω).untopA ω) ∂P + ∫ ω, ((τ ω).untopA : ℝ) ∂P = F x₀ := by
  intro Z τ
  have := hX.isGaussianProcess.isProbabilityMeasure
  set ℱ := Filtration.natural X hm
  have hC : 0 ≤ C := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (exp_pos (K * |y|))
    linarith [abs_nonneg (F y), hb y le_rfl]
  -- the cutoff test function
  have hF2 := contDiff_two_of_hasDerivAt hF hF' hF''c
  have hf2 := contDiff_cut (y := y) hF2
  set f := cut y F
  have hf1' : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).1 hf2).2.2
  have hfd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf2.differentiable (by norm_num) x).hasDerivAt
  have hf'd : ∀ x, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x =>
    (hf1'.differentiable (by norm_num) x).hasDerivAt
  have hf''c : Continuous (deriv (deriv f)) := hf1'.continuous_deriv le_rfl
  obtain ⟨C', hc0, hc1, hc2⟩ := cut_bounds hF hF' hF''c hC hK hb hb' hb''
  have hM := hX.martingale_dynkin hσ hm hcont x₀ hfd hf'd hf''c hK hc0 hc1 hc2
  set M : ℝ≥0 → Ω → ℝ := fun t ω => f (ouPath θ x₀ X t ω) -
    ∫ r in (0 : ℝ)..t, ouGen θ σ (deriv f) (deriv (deriv f)) (ouPath θ x₀ X r ω)
  have hGc : Continuous (ouGen θ σ (deriv f) (deriv (deriv f))) := by
    have := hf1'.continuous
    unfold ouGen
    fun_prop
  have hMcont : ∀ ω, Continuous fun t => M t ω := fun ω => by
    have hg : Continuous fun r : ℝ => ouGen θ σ (deriv f) (deriv (deriv f)) (ouPath θ x₀ X r ω) :=
      hGc.comp (continuous_ouPath θ x₀ hcont ω)
    have hprim := intervalIntegral.continuous_primitive (μ := volume)
      (fun a b => hg.intervalIntegrable a b) 0
    exact (hf2.continuous.comp ((continuous_ouPath θ x₀ hcont ω).comp NNReal.continuous_coe)).sub
      (hprim.comp NNReal.continuous_coe)
  -- the stopping times
  have hZad : StronglyAdapted ℱ Z := fun t =>
    stronglyMeasurable_const.add (Filtration.stronglyAdapted_natural hm t)
  have hZcont : ∀ ω, Continuous fun t => Z t ω := fun ω =>
    (continuous_const.mul (continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).add
      (hcont ω)
  have hT : IsStoppingTime ℱ (hittingAfter Z (Ici y) 0) :=
    isStoppingTime_hittingAfter_of_isClosed hZad.adapted hZcont isClosed_Ici 0
  have hτ : IsStoppingTime ℱ τ := hT.min_const (n : ℝ≥0)
  have hτn : ∀ ω, τ ω ≤ (n : ℝ≥0) := fun ω => min_le_right _ _
  -- the good event `X 0 = 0`
  have h0 := hX.eval_zero_ae_eq_zero
  have hgood : ∀ ω, X 0 ω = 0 → ∀ r : ℝ≥0, (r : WithTop ℝ≥0) ≤ τ ω → Z r ω ≤ y :=
    fun ω hω r hr => le_of_le_hittingAfter (hZcont ω) (by simp [Z, hω, hxy])
      (hr.trans (min_le_left _ _))
  have hτne : ∀ ω, τ ω ≠ ⊤ := fun ω => ne_top_of_le_ne_top WithTop.coe_ne_top (hτn ω)
  have hτle : ∀ ω, (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := fun ω => by
    rw [WithTop.untopA_eq_untop (hτne ω), WithTop.coe_untop]
  -- Dynkin's identity on the good event
  have hident : ∀ᵐ ω ∂P, stoppedValue M τ ω = F (Z (τ ω).untopA ω) + ((τ ω).untopA : ℝ) := by
    filter_upwards [h0] with ω hω
    set s := (τ ω).untopA
    have hZs : Z s ω ≤ y := hgood ω hω s (hτle ω)
    have hint : ∫ r in (0 : ℝ)..(s : ℝ), ouGen θ σ (deriv f) (deriv (deriv f)) (ouPath θ x₀ X r ω) =
        ∫ r in (0 : ℝ)..(s : ℝ), (-1 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le (NNReal.coe_nonneg s)] at hr
      have hrs : Real.toNNReal r ≤ s := Real.toNNReal_le_iff_le_coe.2 hr.2
      have hle : Z (Real.toNNReal r) ω ≤ y :=
        hgood ω hω _ ((mod_cast hrs : ((Real.toNNReal r : ℝ≥0) : WithTop ℝ≥0) ≤ s).trans
          (hτle ω))
      have hpath : ouPath θ x₀ X r ω = Z (Real.toNNReal r) ω := by
        simp only [ouPath, Z, Real.coe_toNNReal _ hr.1]
      rw [hpath]
      have hd : deriv f (Z (Real.toNNReal r) ω) = F' (Z (Real.toNNReal r) ω) ∧
          deriv (deriv f) (Z (Real.toNNReal r) ω) = F'' (Z (Real.toNNReal r) ω) :=
        deriv_cut_eq hF hF' (by linarith)
      have := hgen _ hle
      simp only [ouGen] at this ⊢
      rw [hd.1, hd.2]
      exact this
    change M s ω = _
    simp only [M]
    rw [hint, intervalIntegral.integral_const, ouPath_coe]
    have : f (x₀ * exp (-θ * s) + X s ω) = F (Z s ω) := cut_eq (by simp only [Z] at hZs; linarith)
    rw [this]
    simp only [smul_eq_mul, mul_neg, mul_one, sub_zero, sub_neg_eq_add]
  -- integrability
  have hMint := integrable_stoppedValue hM hMcont hτ hτn
  have hM0 := setIntegral_stoppedValue_eq hM hMcont hτ (s := 0) (zero_le (a := (n : ℝ≥0))) hτn
    MeasurableSet.univ fun _ _ => by simp
  rw [setIntegral_univ, setIntegral_univ] at hM0
  have hM0' : ∫ ω, M 0 ω ∂P = F x₀ := by
    rw [integral_congr_ae (h0.mono fun ω hω => (show M 0 ω = F x₀ by
      simp only [M, NNReal.coe_zero, intervalIntegral.integral_same, sub_zero, ouPath_coe, hω,
        mul_zero, exp_zero, mul_one, add_zero]
      exact cut_eq (by linarith)))]
    simp
  have hτv : Measurable fun ω => ((τ ω).untopA : ℝ) := by
    have hprog : IsStronglyProgressive ℱ (fun (t : ℝ≥0) (_ : Ω) => (t : ℝ)) :=
      (stronglyAdapted_const' ℱ _).isStronglyProgressive_of_continuous
        fun _ => NNReal.continuous_coe
    exact (measurable_stoppedValue hprog hτ).mono hτ.measurableSpace_le le_rfl
  have hτint : Integrable (fun ω => ((τ ω).untopA : ℝ)) P := by
    refine Integrable.of_bound hτv.aestronglyMeasurable (n : ℝ) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    have := hτle ω
    have h2 : (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := this.trans (hτn ω)
    exact_mod_cast WithTop.coe_le_coe.1 h2
  have hFint : Integrable (fun ω => F (Z (τ ω).untopA ω)) P :=
    (hMint.sub hτint).congr (hident.mono fun ω h => by simp only [Pi.sub_apply, h]; ring)
  refine ⟨hT, hFint, hτint, h0.mono fun ω hω => hgood ω hω _ (hτle ω), ?_⟩
  rw [← integral_add hFint hτint, ← hM0', ← hM0]
  exact integral_congr_ae (hident.mono fun ω h => h.symm)

end Core

section Core2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

private lemma untopA_min_coe' (t n : ℝ≥0) :
    (min (t : WithTop ℝ≥0) (n : WithTop ℝ≥0)).untopA = min t n := by
  rw [← WithTop.coe_min]
  simp only [WithTop.untopA, WithTop.untopD_coe]

-- The verification theorem for a process with measurable coordinates.
private lemma firstPassage_core (hθ : 0 < θ) (hσ : σ ≠ 0) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsOrnsteinUhlenbeckFromZero θ σ X P) (hm : ∀ t, StronglyMeasurable (X t))
    (hcont : ∀ ω, Continuous fun t => X t ω) {x₀ y : ℝ} (hxy : x₀ < y)
    {F F' F'' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF''c : Continuous F'') {C K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x ≤ y, |F x| ≤ C * exp (K * |x|)) (hb' : ∀ x ≤ y, |F' x| ≤ C * exp (K * |x|))
    (hb'' : ∀ x ≤ y, |F'' x| ≤ C * exp (K * |x|))
    (hgen : ∀ x ≤ y, ouGen θ σ F' F'' x = -1) (hFy : F y = 0) (hF0 : ∀ x ≤ y, 0 ≤ F x) :
    let T := hittingAfter (fun (t : ℝ≥0) ω => x₀ * exp (-θ * t) + X t ω) (Ici y) 0
    (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧ Integrable (fun ω => (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) P ∧
      ∫ ω, (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ∂P = F x₀ := by
  intro T
  have := hX.isGaussianProcess.isProbabilityMeasure
  set Z : ℝ≥0 → Ω → ℝ := fun t ω => x₀ * exp (-θ * t) + X t ω with hZ
  have hD := fun n : ℕ => dynkin_min hσ hX hm hcont hxy hF hF' hF''c hK hb hb' hb'' hgen n
  have hT : IsStoppingTime (Filtration.natural X hm) T := (hD 0).1
  set τv : ℕ → Ω → ℝ := fun n ω =>
    ((min (T ω) (((n : ℕ) : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) with hτv
  have hτint : ∀ n, Integrable (τv n) P := fun n => (hD n).2.2.1
  have hC : 0 ≤ C := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (exp_pos (K * |y|))
    linarith [abs_nonneg (F y), hb y le_rfl]
  -- `E[T ∧ n] ≤ F x₀`
  have hEle : ∀ n, ∫ ω, τv n ω ∂P ≤ F x₀ := fun n => by
    have h := (hD n).2.2.2.2
    have hnn : 0 ≤ ∫ ω, F (Z (min (T ω) (((n : ℕ) : ℝ≥0) : WithTop ℝ≥0)).untopA ω) ∂P :=
      integral_nonneg_of_ae ((hD n).2.2.2.1.mono fun ω hω => hF0 _ hω)
    simp only [τv]
    linarith
  have h0 := hX.eval_zero_ae_eq_zero
  have hZcont : ∀ ω, Continuous fun t => Z t ω := fun ω =>
    (continuous_const.mul (continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))).add
      (hcont ω)
  -- `T < ∞` almost surely
  have hEtop : MeasurableSet {ω | T ω = ⊤} := hT.measurableSet_eq_top
  have hfin : P.real {ω | T ω = ⊤} = 0 := by
    have hn : ∀ n : ℕ, (n : ℝ) * P.real {ω | T ω = ⊤} ≤ F x₀ := fun n => by
      refine le_trans ?_ (hEle n)
      rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hEtop]
      refine integral_mono ((integrable_const _).indicator hEtop) (hτint n) fun ω => ?_
      by_cases hω : T ω = ⊤
      · simp only [Set.indicator_of_mem (show ω ∈ {ω | T ω = ⊤} from hω), τv, hω,
          le_top, min_eq_right, WithTop.untopA, WithTop.untopD_coe]
        rfl
      · simp only [Set.indicator_of_notMem (show ω ∉ {ω | T ω = ⊤} from hω)]
        exact NNReal.coe_nonneg _
    by_contra hne
    have hpos : 0 < P.real {ω | T ω = ⊤} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    obtain ⟨n, hn'⟩ := exists_nat_gt (F x₀ / P.real {ω | T ω = ⊤})
    have := hn n
    rw [div_lt_iff₀ hpos] at hn'
    linarith
  have hfinae : ∀ᵐ ω ∂P, T ω ≠ ⊤ := by
    rw [ae_iff]
    simp only [ne_eq, not_not]
    rwa [measureReal_eq_zero_iff] at hfin
  set Tv : Ω → ℝ := fun ω => (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)
  -- along integers, `T ∧ n` increases to `T`
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => τv n ω) atTop (𝓝 (Tv ω)) := by
    filter_upwards [hfinae] with ω hω
    lift T ω to ℝ≥0 using hω with t ht
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [τv, ← ht, untopA_min_coe', Tv, WithTop.untopD_coe]
    rw [min_eq_left (hN.trans (mod_cast hn))]
  have hle_T : ∀ᵐ ω ∂P, ∀ n, τv n ω ≤ Tv ω := by
    filter_upwards [hfinae] with ω hω n
    lift T ω to ℝ≥0 using hω with t ht
    simp only [τv, ← ht, untopA_min_coe', Tv, WithTop.untopD_coe]
    exact_mod_cast min_le_left _ _
  have hmono : ∀ᵐ ω ∂P, Monotone fun n => τv n ω := by
    filter_upwards [hfinae] with ω hω n m hnm
    lift T ω to ℝ≥0 using hω with t ht
    simp only [τv, ← ht, untopA_min_coe']
    exact_mod_cast min_le_min_left t (Nat.cast_le.2 hnm)
  have hTaesm : AEStronglyMeasurable Tv P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hτint n).aestronglyMeasurable) hconv
  have hTnn : ∀ ω, 0 ≤ Tv ω := fun ω => NNReal.coe_nonneg _
  -- integrability of `T`
  have hTint : Integrable Tv P := by
    refine ⟨hTaesm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hTnn)]
    have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := P)
      (f := fun n ω => ENNReal.ofReal (τv n ω)) (F := fun ω => ENNReal.ofReal (Tv ω))
      (fun n => (hτint n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (hmono.mono fun ω h n m hnm => ENNReal.ofReal_le_ofReal (h hnm))
      (hconv.mono fun ω h => (ENNReal.continuous_ofReal.tendsto _).comp h)
    have hb : ∀ n, ∫⁻ ω, ENNReal.ofReal (τv n ω) ∂P ≤ ENNReal.ofReal (F x₀) := fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hτint n)
        (ae_of_all _ fun ω => NNReal.coe_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hEle n)
    exact lt_of_le_of_lt (le_of_tendsto' hlim hb) ENNReal.ofReal_lt_top
  -- `E[T ∧ n] → E[T]`
  have hdct : Tendsto (fun n => ∫ ω, τv n ω ∂P) atTop (𝓝 (∫ ω, Tv ω ∂P)) :=
    tendsto_integral_of_dominated_convergence Tv (fun n => (hτint n).aestronglyMeasurable) hTint
      (fun n => by
        filter_upwards [hle_T] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact hω n) hconv
  -- `E[F(Z_{T ∧ n})] → 0`
  set G : ℕ → Ω → ℝ := fun n ω =>
    F (Z (min (T ω) (((n : ℕ) : ℝ≥0) : WithTop ℝ≥0)).untopA ω) with hG
  set A : ℕ → Set Ω := fun n => {ω | (((n : ℕ) : ℝ≥0) : WithTop ℝ≥0) < T ω}
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_lt measurable_const hT.measurable'
  set B := 2 * exp (2 * K * |x₀|) * exp (σ ^ 2 / (2 * θ) * (2 * K) ^ 2 / 2)
  have hB : 0 ≤ B := by positivity
  have hg2 : ∀ n : ℕ, Integrable (fun ω => exp (2 * K * |Z n ω|)) P ∧
      ∫ ω, exp (2 * K * |Z n ω|) ∂P ≤ B := fun n => by
    obtain ⟨hi, hle⟩ := integral_exp_abs_le hθ hX (2 * K) (by positivity)
      (a := x₀ * exp (-θ * (((n : ℕ) : ℝ≥0) : ℝ))) ((n : ℕ) : ℝ≥0)
    refine ⟨hi, hle.trans ?_⟩
    have h1 : exp (2 * K * |x₀ * exp (-θ * (((n : ℕ) : ℝ≥0) : ℝ))|) ≤ exp (2 * K * |x₀|) :=
      exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_ouPath_le hθ x₀ (NNReal.coe_nonneg _))
        (by positivity))
    have := exp_pos (σ ^ 2 / (2 * θ) * (2 * K) ^ 2 / 2)
    simp only [B]
    nlinarith
  have hGbd : ∀ n : ℕ, ∀ c : ℝ, 0 < c → ∫ ω, G n ω ∂P ≤
      (c * (C ^ 2 * B) + P.real (A n) / c) / 2 := fun n c hc => by
    have hpt : ∀ᵐ ω ∂P, G n ω ≤
        (c * (C ^ 2 * exp (2 * K * |Z n ω|)) + (A n).indicator (fun _ => (1 : ℝ)) ω / c) / 2 := by
      filter_upwards [h0, (hD n).2.2.2.1] with ω hω hle
      have hZ0 : Z 0 ω < y := by simp [Z, hω, hxy]
      by_cases hA : ω ∈ A n
      · have hA' : (((n : ℕ) : ℝ≥0) : WithTop ℝ≥0) < T ω := hA
        have hmin : (min (T ω) (((n : ℕ) : ℝ≥0) : WithTop ℝ≥0)).untopA = (n : ℝ≥0) := by
          rw [min_eq_right hA'.le, WithTop.untopA, WithTop.untopD_coe]
        rw [hmin] at hle
        change F (Z (min (T ω) (((n : ℕ) : ℝ≥0) : WithTop ℝ≥0)).untopA ω) ≤ _
        rw [hmin, Set.indicator_of_mem hA]
        have hFb : F (Z (n : ℝ≥0) ω) ≤ C * exp (K * |Z (n : ℝ≥0) ω|) :=
          (le_abs_self _).trans (hb _ hle)
        have hgpos : 0 < exp (K * |Z (n : ℝ≥0) ω|) := exp_pos _
        have hsq : exp (2 * K * |Z (n : ℝ≥0) ω|) = exp (K * |Z (n : ℝ≥0) ω|) ^ 2 := by
          rw [← exp_nat_mul]; ring_nf
        rw [hsq]
        have key : 2 * (C * exp (K * |Z (n : ℝ≥0) ω|)) ≤
            c * (C ^ 2 * exp (K * |Z (n : ℝ≥0) ω|) ^ 2) + 1 / c := by
          rw [← sub_nonneg]
          have : c * (C ^ 2 * exp (K * |Z (n : ℝ≥0) ω|) ^ 2) + 1 / c -
              2 * (C * exp (K * |Z (n : ℝ≥0) ω|)) =
              (c * (C * exp (K * |Z (n : ℝ≥0) ω|)) - 1) ^ 2 / c := by
            field_simp; ring
          rw [this]; positivity
        linarith
      · have hA' : T ω ≤ (((n : ℕ) : ℝ≥0) : WithTop ℝ≥0) := not_lt.1 hA
        have hne : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hA'
        have hZT : Z (T ω).untopA ω = y := apply_hittingAfter_eq (Z := Z) (hZcont ω) hZ0 hne
        simp only [G]
        rw [min_eq_left hA', hZT, hFy, Set.indicator_of_notMem hA, zero_div, add_zero]
        positivity
    have hint1 : Integrable (fun ω => (c * (C ^ 2 * exp (2 * K * |Z n ω|)) +
        (A n).indicator (fun _ => (1 : ℝ)) ω / c) / 2) P :=
      ((((hg2 n).1.const_mul (C ^ 2)).const_mul c).add
        (((integrable_const (1 : ℝ)).indicator (hAm n)).div_const c)).div_const 2
    calc ∫ ω, G n ω ∂P ≤ ∫ ω, (c * (C ^ 2 * exp (2 * K * |Z n ω|)) +
          (A n).indicator (fun _ => (1 : ℝ)) ω / c) / 2 ∂P := integral_mono_ae (hD n).2.1 hint1 hpt
      _ = (c * (C ^ 2 * ∫ ω, exp (2 * K * |Z n ω|) ∂P) + P.real (A n) / c) / 2 := by
        rw [integral_div, integral_add (((hg2 n).1.const_mul (C ^ 2)).const_mul c)
          (((integrable_const (1 : ℝ)).indicator (hAm n)).div_const c), integral_const_mul,
          integral_const_mul, integral_div, integral_indicator_const _ (hAm n), smul_eq_mul,
          mul_one]
      _ ≤ (c * (C ^ 2 * B) + P.real (A n) / c) / 2 := by
        gcongr
        exact (hg2 n).2
  have hGnn : ∀ n : ℕ, 0 ≤ ∫ ω, G n ω ∂P := fun n =>
    integral_nonneg_of_ae ((hD n).2.2.2.1.mono fun ω hω => hF0 _ hω)
  have hpA : Tendsto (fun n => P.real (A n)) atTop (𝓝 0) := by
    have hanti : Antitone A := fun n m hnm ω (hω : (((m : ℕ) : ℝ≥0) : WithTop ℝ≥0) < T ω) =>
      show (((n : ℕ) : ℝ≥0) : WithTop ℝ≥0) < T ω from
        lt_of_le_of_lt (WithTop.coe_le_coe.2 (Nat.cast_le.2 hnm)) hω
    have hinter : (⋂ n, A n) = {ω | T ω = ⊤} := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, A]
      constructor
      · intro h
        by_contra hne
        lift T ω to ℝ≥0 using hne with t ht
        obtain ⟨N, hN⟩ := exists_nat_ge t
        exact absurd (h N) (not_lt.2 (mod_cast hN))
      · intro h n; rw [h]; exact WithTop.coe_lt_top _
    have h := tendsto_measure_iInter_atTop (μ := P) (fun n => (hAm n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    rw [hinter, show P {ω | T ω = ⊤} = 0 from (measureReal_eq_zero_iff).1 hfin] at h
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    exact this
  have hGlim : Tendsto (fun n => ∫ ω, G n ω ∂P) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set c := ε / (C ^ 2 * B + 1)
    have hc : 0 < c := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hpA) (c * ε) (mul_pos hc hε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hGbd n c hc
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hGnn n)]
    have h3 : c * (C ^ 2 * B) < ε := by
      have : c * (C ^ 2 * B + 1) = ε := by simp only [c]; field_simp
      nlinarith
    have h4 : P.real (A n) / c < ε := by rw [div_lt_iff₀ hc]; linarith
    linarith
  -- conclusion
  have hlim2 : Tendsto (fun n => ∫ ω, τv n ω ∂P) atTop (𝓝 (F x₀ - 0)) := by
    refine (tendsto_const_nhds.sub hGlim).congr fun n => ?_
    have := (hD n).2.2.2.2
    simp only [G, τv] at this ⊢
    linarith
  refine ⟨hfinae, hTint, ?_⟩
  rw [tendsto_nhds_unique hdct hlim2, sub_zero]

end Core2

section Modification

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

-- A process with continuous paths and almost everywhere measurable coordinates agrees, outside a
-- null set and at all times at once, with a process with continuous paths and measurable
-- coordinates.
lemma exists_measurable_modification {X : ℝ≥0 → Ω → ℝ} (hX : ∀ t, AEMeasurable (X t) P)
    (hcont : ∀ ω, Continuous fun t => X t ω) :
    ∃ X' : ℝ≥0 → Ω → ℝ, (∀ t, StronglyMeasurable (X' t)) ∧ (∀ ω, Continuous fun t => X' t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω := by
  classical
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  set Y : D → Ω → ℝ := fun d => (hX d).mk (X d)
  have hY : ∀ d, Measurable (Y d) := fun d => (hX d).measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ d : D, X d ω = Y d ω := ae_all_iff.2 fun d => (hX d).ae_eq_mk
  set N := toMeasurable P {ω | ¬ ∀ d : D, X d ω = Y d ω}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hPN : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hae
  have hgood : ∀ ω ∉ N, ∀ d : D, X d ω = Y d ω := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  set X' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else X t ω
  refine ⟨X', fun t => ?_, fun ω => ?_, ?_⟩
  · -- `X' t` is a limit of the measurable functions `if · ∈ N then 0 else Y d ·` along `d → t`
    obtain ⟨u, hu, hut⟩ :=
      (hDd.closure_eq ▸ Set.mem_univ t : t ∈ closure D) |> mem_closure_iff_seq_limit.1
    refine (measurable_of_tendsto_metrizable (f := fun n ω => if ω ∈ N then 0 else Y ⟨u n, hu n⟩ ω)
      (fun n => Measurable.ite hN measurable_const (hY _)) ?_).stronglyMeasurable
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ N
    · simp only [X', hω, ↓reduceIte]; exact tendsto_const_nhds
    · simp only [X', hω, ↓reduceIte]
      refine ((hcont ω).tendsto t |>.comp hut).congr fun n => ?_
      simp only [Function.comp_apply]
      exact hgood ω hω ⟨u n, hu n⟩
  · by_cases hω : ω ∈ N
    · simp only [X', hω, ↓reduceIte]; exact continuous_const
    · simp only [X', hω, ↓reduceIte]; exact hcont ω
  · rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hPN
    by_contra hωN
    exact hω fun t => by simp [X', hωN]

end Modification

section FirstPassage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {θ σ : ℝ}

private lemma covariance_congr_ae {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  unfold covariance
  rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-- **Mean first-passage time of the Ornstein–Uhlenbeck process (verification theorem).** Let `X`
be an Ornstein–Uhlenbeck process started at `0` (`IsOrnsteinUhlenbeckFromZero θ σ X P`) with
`σ ≠ 0` and every path continuous, let `x₀ < y`, and let `T` be the first time
`Z t = x₀ e^{-θt} + X t` is in `[y, ∞)` (`hittingAfter`, `⊤` if it never is). Let `F` have
derivative `F'` and `F'` have derivative `F''` at every point, with `F''` continuous, and suppose
that for all `x ≤ y`: `|F x|, |F' x|, |F'' x| ≤ C e^{K|x|}` for some `C` and `0 ≤ K`,
`ouGen θ σ F' F'' x = -1` and `0 ≤ F x`; and that `F y = 0`. Then `T` is finite almost surely,
its value `untopD 0` is integrable, and its mean is `F x₀`.

Source: derived here: optional stopping of the Dynkin martingale of a cutoff of `F` at `T ∧ n`,
then `n → ∞` by monotone and dominated convergence. -/
theorem _root_.ProbabilityTheory.IsOrnsteinUhlenbeckFromZero.integral_hittingAfter
    {X : ℝ≥0 → Ω → ℝ} (hX : IsOrnsteinUhlenbeckFromZero θ σ X P) (hσ : σ ≠ 0)
    (hcont : ∀ ω, Continuous fun t => X t ω) {x₀ y : ℝ} (hxy : x₀ < y)
    {F F' F'' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (hF' : ∀ x, HasDerivAt F' (F'' x) x)
    (hF''c : Continuous F'') {C K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x ≤ y, |F x| ≤ C * exp (K * |x|)) (hb' : ∀ x ≤ y, |F' x| ≤ C * exp (K * |x|))
    (hb'' : ∀ x ≤ y, |F'' x| ≤ C * exp (K * |x|))
    (hgen : ∀ x ≤ y, ouGen θ σ F' F'' x = -1) (hFy : F y = 0) (hF0 : ∀ x ≤ y, 0 ≤ F x) :
    let T := hittingAfter (fun (t : ℝ≥0) ω => x₀ * exp (-θ * t) + X t ω) (Ici y) 0
    (∀ᵐ ω ∂P, T ω ≠ ⊤) ∧ Integrable (fun ω => (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ)) P ∧
      ∫ ω, (((T ω).untopD (0 : ℝ≥0) : ℝ≥0) : ℝ) ∂P = F x₀ := by
  intro T
  have hθ : 0 < θ := hX.rate_pos
  obtain ⟨X', hm', hcont', hae⟩ :=
    exists_measurable_modification (fun t => hX.isGaussianProcess.aemeasurable t) hcont
  have hXX' : ∀ t, X t =ᵐ[P] X' t := fun t => hae.mono fun ω h => (h t).symm
  have hX' : IsOrnsteinUhlenbeckFromZero θ σ X' P :=
    { rate_pos := hX.rate_pos
      isGaussianProcess := hX.isGaussianProcess.congr hXX'
      integral_eval := fun t => by rw [← integral_congr_ae (hXX' t), hX.integral_eval]
      covariance_eval := fun s t => by
        rw [← covariance_congr_ae (hXX' s) (hXX' t), hX.covariance_eval] }
  obtain ⟨h1, h2, h3⟩ := firstPassage_core hθ hσ hX' hm' hcont' hxy hF hF' hF''c hK hb hb' hb''
    hgen hFy hF0
  have hT : ∀ᵐ ω ∂P, hittingAfter (fun (t : ℝ≥0) ω => x₀ * exp (-θ * t) + X' t ω) (Ici y) 0 ω =
      T ω := by
    filter_upwards [hae] with ω hω
    simp only [T, hittingAfter]
    have e : ∀ j : ℝ≥0, x₀ * exp (-θ * j) + X' j ω = x₀ * exp (-θ * j) + X j ω := fun j => by
      rw [hω j]
    split_ifs with h1 h2 h2
    · simp only [e]
    · exact absurd (by obtain ⟨j, hj, hj'⟩ := h1; exact ⟨j, hj, e j ▸ hj'⟩) h2
    · exact absurd (by obtain ⟨j, hj, hj'⟩ := h2; exact ⟨j, hj, (e j).symm ▸ hj'⟩) h1
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1, hT] with ω h h' using h' ▸ h
  · exact h2.congr (hT.mono fun ω h => by simp only [h])
  · rw [← h3]
    exact integral_congr_ae (hT.mono fun ω h => by simp only [h])

end FirstPassage

end ProbabilityTheory.OrnsteinUhlenbeck
