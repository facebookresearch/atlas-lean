/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Probability.Martingale.Basic
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact

/-!
# Hitting times of closed sets and optional stopping for continuous processes

Private lemmas shared by the modules that study first passages of continuous processes, which
reach them with `import all`:

* for a process with continuous paths in a pseudo-emetric space, a finite first visit to a closed
  set after a time `n` is attained; it is at most `t` exactly when the path is in the set at some
  time of `[n, t]`; and, for an adapted process and a densely ordered separable index, it is a
  stopping time for every filtration;
* for a continuous martingale indexed by `ℝ≥0` and a bounded stopping time, the stopped value is
  integrable, and its integral over an event of `ℱ s` on which the stopping time is at least `s`
  is that of the martingale at time `s`.
-/

-- The OU first-passage module and `NeutralFirstArrival` use the private declarations of this module
-- through `import all`.
set_option linter.privateModule false

public section

open MeasureTheory Filter Topology Real Set ProbabilityTheory
open scoped NNReal ENNReal

namespace MathlibExt.Probability.ContinuousHitting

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

end MathlibExt.Probability.ContinuousHitting
