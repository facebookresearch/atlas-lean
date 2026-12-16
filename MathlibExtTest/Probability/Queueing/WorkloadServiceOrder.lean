/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Queueing.WorkloadServiceOrder

/-! # Two simultaneous unit demands, served in opposite orders -/

open MeasureTheory Set Filter WantedExt.Probability.WorkloadServiceOrder
open scoped Topology

-- Discipline k serves customer k first, then the other customer.
private noncomputable def remaining (k i : Fin 2) (t : ℝ) : ℝ :=
  if t < 1 then 0 else if i = k then max 0 (2 - t) else min 1 (max 0 (3 - t))

private lemma total (k : Fin 2) (t : ℝ) :
    workload (remaining k) t = if t < 1 then 0 else max 0 (3 - t) := by
  rw [workload, tsum_fintype, Fin.sum_univ_two]
  fin_cases k <;> simp [remaining, max_def, min_def] <;> split_ifs <;> linarith

private lemma served (s t : ℝ) (hst : s ≤ t) :
    (∫ u in s..t, if 1 ≤ u ∧ u < 3 then (1 : ℝ) else 0) = max 0 (min t 3 - max s 1) := by
  have he : (fun u : ℝ ↦ if 1 ≤ u ∧ u < 3 then (1 : ℝ) else 0) =
      (Ico (1 : ℝ) 3).indicator 1 := by
    ext u; by_cases h : 1 ≤ u ∧ u < 3 <;> simp [Set.indicator, h]
  rw [he, intervalIntegral.integral_of_le hst, setIntegral_indicator measurableSet_Ico]
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
  have hs : Ioc s t ∩ Ico 1 3 =ᵐ[volume] Ioc s t ∩ Ioc 1 3 :=
    EventuallyEqSet.inter EventuallyEqSet.rfl (Ico_ae_eq_Ioc (μ := volume))
  rw [measureReal_congr hs, Ioc_inter_Ioc, Real.volume_real_Ioc, max_comm]

private lemma lawful (k : Fin 2) : IsWorkConserving (fun _ ↦ 1) (fun _ ↦ 1) (remaining k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i t; simp only [remaining, max_def, min_def]; split_ifs <;> grind
  · intro i s t hs hst; simp only [remaining, max_def, min_def]; split_ifs <;> grind
  · simp_rw [funext (total k)]; apply Measurable.ite measurableSet_Iio measurable_const; fun_prop
  · intro s t hs hst
    have htime (u : ℝ) : (if 0 < workload (remaining k) u then (1 : ℝ) else 0) =
        if 1 ≤ u ∧ u < 3 then 1 else 0 := by
      rw [total]; simp only [max_def]; split_ifs <;> grind
    simp_rw [htime]; rw [served _ _ hst, total, total, arrivalWork, tsum_fintype, Fin.sum_univ_two]
    simp only [max_def, min_def]; split_ifs <;> grind

-- At time 3/2 the first customer's residual depends on the discipline. The theorem still
-- gives identical workloads at every time, including the jump from zero to two at time one.
example : remaining 0 0 (3 / 2) ≠ remaining 1 0 (3 / 2) ∧
    (∀ t ≥ 0, workload (remaining 0) t = workload (remaining 1) t) ∧
    workload (remaining 0) 1 = 2 ∧ Tendsto (workload (remaining 0)) (𝓝[<] 1) (𝓝 0) := by
  have h := workloadIndependentOfServiceOrder (μ := Measure.dirac ())
    (fun (_ : Unit) (_ : Fin 2) ↦ 1) (fun _ _ ↦ 1) (fun k _ ↦ remaining k)
    (fun _ _ _ ↦ Set.toFinite _) (by intros; norm_num) (fun k _ ↦ lawful k)
    (fun _ ↦ by rw [total, total])
  have h1 : workload (remaining 0) 1 = 2 := by norm_num [total]
  refine ⟨by norm_num [remaining], (h.1 ()).1, h1, ?_⟩
  simpa [h1, tsum_fintype, Fin.sum_univ_two] using (h.1 ()).2.1 0 1 zero_lt_one
