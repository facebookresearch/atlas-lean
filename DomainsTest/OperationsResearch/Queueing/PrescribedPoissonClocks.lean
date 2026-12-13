/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.OperationsResearch.Queueing.PrescribedPoissonClocks
import Domains.Biology.Epidemiology.StochasticSIRChain
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for finite queues driven by two specified clocks

Use independent Poisson counts built from two streams of unit exponentials. Start a single
place empty. The exact occupancy probability after time `t` is `(1 - exp (-2*t))/2`, not
the probability `1 - exp (-t)` that an arrival has occurred. For two places, failure rates
and acceptance differ between the two models. A deterministic jump example also checks the
pre-arrival convention independently of the semigroup.
-/

namespace DomainsTest.OperationsResearch.Queueing.PrescribedPoissonClocks

open Filter Set MeasureTheory ProbabilityTheory
open MathlibExt.Biology.Epidemiology.StochasticSIR
open WantedExt.Probability.FiniteSingleServerQueue
open scoped NNReal Topology Matrix

noncomputable section

private abbrev Input := (ℕ → ℝ) × (ℕ → ℝ)
private def A (t : ℝ≥0) (p : Input) := clockCount p.1 t
private def D (t : ℝ≥0) (p : Input) := clockCount p.2 t

private lemma count_meas : Measurable clockCount := by
  apply measurable_pi_iff.mpr
  intro t
  apply measurable_ncard.comp
  apply measurable_set_iff.mpr
  intro k
  exact measurableSet_setOfPred.mp (measurableSet_le
    (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j) measurable_const)

private lemma independent : IndepFun (fun ω t ↦ A t ω) (fun ω t ↦ D t ω) clockLaw :=
  indepFun_prod count_meas count_meas

private lemma cadlag_count {e : ℕ → ℝ} (hp : ∀ i, 0 < e i) (hm : Monotone (clockCount e)) :
    IsCadlag (clockCount e) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨_, hm.tendsto_leftLim t⟩⟩
  let k := clockCount e t
  let u : ℝ≥0 := ⟨arrival e (k + 1), Finset.sum_nonneg fun j _ ↦ (hp j).le⟩
  have h := PoissonProcess.isLeast_count_arrivalTime (T := fun j (e : ℕ → ℝ) ↦ e j) hp (k + 1)
  have before : t < u := by
    by_contra! bad
    exact Nat.not_succ_le_self k (h.1.trans (hm bad))
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds before),
    self_mem_nhdsWithin] with v hv hv'
  apply Nat.le_antisymm (hm (show t < v from hv').le)
  by_contra! bad
  exact (not_le.mpr (show v < u from hv)) (h.2 (Nat.succ_le_of_lt bad))

private lemma cA : ∀ᵐ ω ∂clockLaw, IsCadlag fun t ↦ A t ω := by
  filter_upwards [ae_clockLaw_pos, isPoissonProcess_clockCount_fst.ae_monotone] with ω h m
  exact cadlag_count h.1 m

private lemma cD : ∀ᵐ ω ∂clockLaw, IsCadlag fun t ↦ D t ω := by
  filter_upwards [ae_clockLaw_pos, isPoissonProcess_clockCount_snd.ae_monotone] with ω h m
  exact cadlag_count h.2 m

private def model (f : Bool) (m : ℕ) := finiteSingleServerQueueModels clockLaw f m 1 1
  zero_lt_one zero_lt_one 0 A D isPoissonProcess_clockCount_fst isPoissonProcess_clockCount_snd
  independent cA cD

private lemma one_place (f : Bool) : generator f 1 1 1 = !![-1, 1; 1, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> cases f <;>
    norm_num [generator, upwardRate, downwardRate, Matrix.of_apply, Fin.isValue]

example (f : Bool) (t : ℝ≥0) : clockLaw.real {ω | (model f 1).val t ω = 1} =
    (1 - Real.exp (-(2 * t))) / 2 := by
  let X := (model f 1).val
  have h := (model f 1).property.2.2.2.1 0 t 1 Set.univ MeasurableSet.univ
  simp only [Set.univ_inter, zero_add, Measure.restrict_univ] at h
  have init : ∀ᵐ ω ∂clockLaw, X 0 ω = 0 := (model f 1).property.2.2.2.2.mono fun _ hω ↦ hω.1
  change clockLaw.real {ω | X t ω = 1} = ∫ ω,
    ctmcTransition (generator f 1 1 1) t (X 0 ω) 1 ∂clockLaw at h
  rw [h, one_place, ctmcTransition_twoStateRate (by norm_num : (1 : ℝ) + 1 ≠ 0)]
  calc
    _ = ∫ _ : Input, stickyKernel ![(1 : ℝ) / (1 + 1), 1 / (1 + 1)]
        (Real.exp (-((1 + 1) * (t : ℝ)))) (0 : Fin 2) 1 ∂clockLaw :=
      integral_congr_ae (init.mono fun _ e ↦ by rw [e])
    _ = _ := by simp [stickyKernel, equalInput]; ring

-- From zero down machines a failure can come from either working machine. The loss queue
-- has just one external input at that state. At capacity neither model can increase further.
example : generator true 2 3 5 0 1 = 6 ∧ generator false 2 3 5 0 1 = 3 ∧
    generator true 2 3 5 2 2 = -5 ∧ generator false 2 3 5 2 1 = 5 := by
  norm_num [generator, upwardRate, downwardRate, Fin.isValue]

private def attempts (t : ℝ≥0) (_ : Unit) : ℕ := if t < 1 then 0 else 1
private def fills (t : ℝ≥0) (_ : Unit) : Fin 2 := if t < 1 then 0 else 1

-- An attempt at time 1 filled the queue. Inspecting the post-arrival state instead of the
-- pre-arrival state would incorrectly count the accepted attempt as a loss.
example : arrivalCount false 1 attempts fills 1 () = 1 ∧ fills 1 () = 1 := by
  have hit : PoissonProcess.hittingTime attempts 1 () = 1 := by
    unfold PoissonProcess.hittingTime
    have eq : {t : ℝ≥0 | 1 ≤ attempts t ()} = Set.Ici 1 := by
      ext t; by_cases ht : t < 1 <;> simp [attempts, ht, le_of_not_gt, not_le.mpr]
    rw [eq, csInf_Ici]
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have left : (fun t ↦ fills t ()).leftLim 1 = 0 := by
    apply leftLim_eq_of_tendsto; apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp [fills, show u < 1 from hu]
  constructor
  · simp only [arrivalCount, Bool.false_eq_true, ite_false,
      show attempts 1 () = 1 by simp [attempts],
      Finset.sum_range_one, Nat.zero_add, hit, left]; rfl
  · simp [fills]

-- This event observes two times, not just the state from which the chain restarts.
example (f : Bool) (u s t : ℝ≥0) (hu : u ≤ s) :
    let X := (model f 1).val
    let E := {ω | X u ω = 0 ∧ X s ω = 1}
    clockLaw.real (E ∩ {ω | X (s + t) ω = 1}) =
      clockLaw.real E * ((1 + Real.exp (-(2 * t))) / 2) := by
  intro X E
  let B : Set (Set.Iic s → Fin 2) := {w | w ⟨u, hu⟩ = 0 ∧ w ⟨s, le_rfl⟩ = 1}
  have hB : MeasurableSet B := (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter
    (measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
  have he : MeasurableSet[MeasurableSpace.comap (fun ω (v : Set.Iic s) ↦ X v ω) inferInstance] E :=
    ⟨B, hB, rfl⟩
  have mz (t : ℝ≥0) : Measurable (X t) :=
    (model f 1).property.2.1.comp (measurable_const.prodMk measurable_id)
  have em : MeasurableSet E := (measurableSet_eq_fun (mz u) measurable_const).inter
    (measurableSet_eq_fun (mz s) measurable_const)
  rw [(model f 1).property.2.2.2.1 s t 1 E he]
  change ∫ o in E, ctmcTransition (generator f 1 1 1) t (X s o) 1 ∂clockLaw = _
  rw [one_place, ctmcTransition_twoStateRate (by norm_num : (1 : ℝ) + 1 ≠ 0)]
  let k := stickyKernel ![(1 : ℝ) / (1 + 1), 1 / (1 + 1)] (Real.exp (-((1 + 1) * (t : ℝ))))
  calc
    _ = ∫ _ in E, k 1 1 ∂clockLaw :=
      setIntegral_congr_fun em (fun o ho ↦ congrArg (k · 1) ho.2)
    _ = _ := by simp [k, stickyKernel, equalInput]; ring_nf; simp

-- On this path the three primitive times (calendar, machine exposure, and service)
-- are all different. There are three working machines before time 1 and one afterwards.
private def downMachines (t : ℝ≥0) (_ : Unit) : Fin 4 := if t < 1 then 0 else 2

private lemma split_cost (g : Fin 4 → ℝ) :
    elapsed 3 downMachines g 3 () = (g 0 + 2 * g 2).toNNReal := by
  let h (s : ℝ) := g (downMachines s.toNNReal ())
  have eq₀ : ∀ s ∈ Set.Ico (0 : ℝ) 1, h s = g 0 := by
    intro s hs
    simp [h, downMachines, hs.2]
  have eq₂ : ∀ s ∈ Set.Ico (1 : ℝ) 3, h s = g 2 := by
    intro s hs
    simp [h, downMachines, not_lt.mpr hs.1]
  have one := TwoChannel.integral_eq_of_forall_Ico (by norm_num : (0 : ℝ) ≤ 1) eq₀
  have two := TwoChannel.integral_eq_of_forall_Ico (by norm_num : (1 : ℝ) ≤ 3) eq₂
  have int (a b : ℝ) : IntervalIntegrable h volume a b := by
    have eq : h = fun s ↦ if s.toNNReal < 1 then g 0 else g 2 := by
      funext s; dsimp [h, downMachines]; split_ifs <;> rfl
    rw [eq]
    apply (intervalIntegrable_const (c := max ‖g 0‖ ‖g 2‖)).mono_fun
    · exact (Measurable.ite (measurableSet_lt measurable_real_toNNReal measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
    · apply ae_of_all; intro s
      rw [Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))]
      dsimp only; split_ifs
      · exact le_max_left ..
      · exact le_max_right ..
  change (∫ s in (0 : ℝ)..3, h s).toNNReal = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 1) (int 1 3), one, two]
  congr 1
  ring

example : elapsed 3 downMachines (fun i ↦ ((3 - i.val : ℕ) : ℝ)) 3 () = 5 ∧
    elapsed 3 downMachines (fun i ↦ if 0 < i.val then 1 else 0) 3 () = 2 := by
  rw [split_cost, split_cost]; norm_num

end
end DomainsTest.OperationsResearch.Queueing.PrescribedPoissonClocks
