/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.VelocityMoments
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for velocity moments of plasma species

A two-species family with opposite charges tests the velocity moments: a vanishing
species with zero number density, and an indicator species supported on the coordinate
box with each coordinate in `[0, 2]`, whose number density is eight. The tests cover
vanishing flux and sources at zero density, finite flux and nonnegative density,
total charge minus eight, total current, and bulk velocity, pressure tensor entries
and scalar pressure with its unfolded trace at positive density.

Sources: Richard Fitzpatrick, *Plasma Physics*, "Moments of Distribution Function",
https://farside.ph.utexas.edu/teaching/plasma/Plasma/node45.html, Eqs. (4.4)–(4.8) and
(4.11)–(4.14). The source's bold lowercase pressure tensor is denoted by `P` here.
-/

namespace MathlibExtTest.Physics.VelocityMoments

open MeasureTheory
open scoped BigOperators

private def boxPiSet : Set (Fin 3 → ℝ) := Set.Icc (fun _ => 0) (fun _ => 2)

private def boxSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ∀ i, v i ∈ Set.Icc (0 : ℝ) 2}

private def testM : Fin 2 → ℝ := fun _ => 2

private def testQ : Fin 2 → ℝ := fun s => if s = 0 then 1 else -1

private noncomputable def testF : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
  fun s => if s = 0 then 0 else boxSet.indicator (M := ℝ) 1

private theorem testM_one : testM 1 = 2 := rfl

private theorem testQ_zero : testQ 0 = 1 := rfl

private theorem testQ_one : testQ 1 = -1 := rfl

private theorem testF_zero : testF 0 = 0 := rfl

private theorem testF_one : testF 1 = boxSet.indicator (M := ℝ) 1 := rfl

private theorem coord_meas (i : Fin 3) :
    Measurable (fun v : EuclideanSpace ℝ (Fin 3) => v i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).measurable

private theorem boxPi_meas : MeasurableSet boxPiSet := measurableSet_Icc

private theorem box_meas : MeasurableSet boxSet := by
  have heq : boxSet = ⋂ i, (fun v : EuclideanSpace ℝ (Fin 3) => v i) ⁻¹' (Set.Icc 0 2) := by
    ext v
    simp [boxSet]
  rw [heq]
  exact MeasurableSet.iInter fun i => coord_meas i measurableSet_Icc

private theorem vol_boxPi : volume boxPiSet = 8 := by
  rw [boxPiSet, Real.volume_Icc_pi]
  norm_num [Fin.prod_univ_three]

private theorem boxEqPreimage : boxSet =
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' boxPiSet := by
  ext v
  constructor
  · intro hv
    change (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm v ∈ boxPiSet
    rw [boxPiSet, Set.mem_Icc]
    constructor <;> intro i
    · exact (Set.mem_Icc.mp (hv i)).1
    · exact (Set.mem_Icc.mp (hv i)).2
  · intro hv
    change ∀ i, v i ∈ Set.Icc (0 : ℝ) 2
    intro i
    have hmem : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm v ∈ boxPiSet := hv
    rw [boxPiSet, Set.mem_Icc] at hmem
    exact Set.mem_Icc.mpr ⟨hmem.1 i, hmem.2 i⟩

private theorem vol_box : volume boxSet = 8 := by
  have hmap :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).map_eq
  have hmeas : Measurable ⇑(MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurable
  rw [boxEqPreimage, ← Measure.map_apply hmeas boxPi_meas, hmap, vol_boxPi]

private theorem ind_meas : Measurable (boxSet.indicator (M := ℝ) 1) :=
  measurable_const.indicator box_meas

private theorem ind_nonneg : ∀ v, 0 ≤ boxSet.indicator (M := ℝ) 1 v := by
  intro v
  by_cases hv : v ∈ boxSet
  · rw [Set.indicator_of_mem hv _]
    exact zero_le_one
  · rw [Set.indicator_of_notMem hv _]

private theorem ind_int : Integrable (boxSet.indicator (M := ℝ) 1) volume := by
  rw [integrable_indicator_iff box_meas]
  exact integrableOn_const (by rw [vol_box]; norm_num)

private theorem norm_sq_eq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v
  simpa [Real.norm_eq_abs, sq_abs] using h

private theorem norm_sq_le (v : EuclideanSpace ℝ (Fin 3)) (hv : v ∈ boxSet) :
    ‖v‖ ^ 2 ≤ 12 := by
  rw [norm_sq_eq]
  have h4 : ∀ i : Fin 3, (v i) ^ 2 ≤ 4 := by
    intro i
    have h0 : (0 : ℝ) ≤ v i := (Set.mem_Icc.mp (hv i)).1
    have h2 : v i ≤ 2 := (Set.mem_Icc.mp (hv i)).2
    nlinarith
  calc ∑ i, (v i) ^ 2 ≤ ∑ _i : Fin 3, (4 : ℝ) := Finset.sum_le_sum fun i _ => h4 i
    _ = 12 := by rw [Fin.sum_univ_three]; norm_num

private theorem ind_second :
    Integrable (fun v => ‖v‖ ^ 2 * boxSet.indicator (M := ℝ) 1 v) volume := by
  have hdom : Integrable (fun v => 12 * boxSet.indicator (M := ℝ) 1 v) volume :=
    ind_int.const_mul 12
  have hmeas : AEStronglyMeasurable
      (fun v => ‖v‖ ^ 2 * boxSet.indicator (M := ℝ) 1 v) volume :=
    ((measurable_norm.pow_const 2).mul ind_meas).aestronglyMeasurable
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ boxSet
  · rw [Set.indicator_of_mem hv _]
    simp only [Pi.one_apply]
    have hnn : (0 : ℝ) ≤ ‖v‖ ^ 2 := sq_nonneg _
    have hnorm : ‖‖v‖ ^ 2 * (1 : ℝ)‖ = ‖v‖ ^ 2 := by
      rw [mul_one, Real.norm_eq_abs, abs_of_nonneg hnn]
    rw [hnorm, mul_one]
    exact norm_sq_le v hv
  · rw [Set.indicator_of_notMem hv _]
    simp

private theorem box_density : (∫ v, boxSet.indicator (M := ℝ) 1 v) = 8 := by
  rw [integral_indicator box_meas]
  simp only [Pi.one_apply]
  rw [setIntegral_const]
  have hreal : volume.real boxSet = 8 := by
    have htoReal : (volume boxSet).toReal = 8 := by rw [vol_box]; norm_num
    exact htoReal
  rw [hreal]
  norm_num

private theorem testM_pos : ∀ s : Fin 2, 0 < testM s := fun _ => zero_lt_two

private theorem testF_meas : ∀ s, Measurable (testF s) := by
  intro s
  by_cases hs : s = 0
  · have hFs : testF s = 0 := by simp [testF, hs]
    rw [hFs]
    exact measurable_const
  · have hFs : testF s = boxSet.indicator (M := ℝ) 1 := by simp [testF, hs]
    rw [hFs]
    exact ind_meas

private theorem testF_nonneg : ∀ s v, 0 ≤ testF s v := by
  intro s v
  by_cases hs : s = 0
  · have hFs : testF s = 0 := by simp [testF, hs]
    rw [hFs]
    exact le_rfl
  · have hFs : testF s = boxSet.indicator (M := ℝ) 1 := by simp [testF, hs]
    rw [hFs]
    exact ind_nonneg v

private theorem testF_int : ∀ s, Integrable (testF s) volume := by
  intro s
  by_cases hs : s = 0
  · have hFs : testF s = 0 := by simp [testF, hs]
    rw [hFs]
    simp
  · have hFs : testF s = boxSet.indicator (M := ℝ) 1 := by simp [testF, hs]
    rw [hFs]
    exact ind_int

private theorem testF_second :
    ∀ s, Integrable (fun v => ‖v‖ ^ 2 * testF s v) volume := by
  intro s
  by_cases hs : s = 0
  · have hFs : testF s = 0 := by simp [testF, hs]
    rw [hFs]
    simp
  · have hFs : testF s = boxSet.indicator (M := ℝ) 1 := by simp [testF, hs]
    rw [hFs]
    exact ind_second

private theorem zero_density_zero_sources :
    (∫ v, testF 0 v) = 0 ∧ (∀ i, (∫ v, v i * testF 0 v) = 0) ∧
    testQ 0 * (∫ v, testF 0 v) = 0 := by
  have n0 : (∫ v, testF 0 v) = 0 := by rw [testF_zero]; simp
  have hvel := MathlibExt.Physics.velocity_moments testM testQ testF
    testM_pos testF_meas testF_nonneg testF_int testF_second
  obtain ⟨hρ, hJ, hs⟩ := hvel
  have hz := (hs 0).2.2.1 n0
  have hΓ0 : (fun i => ∫ v, v i * testF 0 v) = 0 := hz.2.1
  refine ⟨n0, fun i => congrFun hΓ0 i, hz.2.2.1⟩

private theorem box_density_eight : (∫ v, testF 1 v) = 8 := by
  rw [testF_one]
  exact box_density

private theorem box_flux_finite :
    (∀ i, Integrable (fun v => v i * testF 1 v) volume) ∧ 0 ≤ (∫ v, testF 1 v) := by
  have hvel := MathlibExt.Physics.velocity_moments testM testQ testF
    testM_pos testF_meas testF_nonneg testF_int testF_second
  obtain ⟨hρ, hJ, hs⟩ := hvel
  have h1 := hs 1
  exact ⟨fun i => h1.2.1 i, h1.1⟩

private theorem total_charge_neg_eight :
    (∑ s : Fin 2, testQ s * (∫ v, testF s v)) = -8 := by
  have n0 : (∫ v, testF 0 v) = 0 := by rw [testF_zero]; simp
  rw [Fin.sum_univ_two, testQ_zero, testQ_one, n0, box_density_eight]
  norm_num

private theorem total_current_eq (i : Fin 3) :
    (∑ s : Fin 2, testQ s * (∫ v, v i * testF s v)) = -(∫ v, v i * testF 1 v) := by
  have g0 : (∫ v, v i * testF 0 v) = 0 := by rw [testF_zero]; simp
  rw [Fin.sum_univ_two, testQ_zero, testQ_one, g0]
  ring

private theorem box_bulk_pressure :
    ∃ (u : 0 < (∫ v, testF 1 v) → EuclideanSpace ℝ (Fin 3))
      (P : 0 < (∫ v, testF 1 v) → Fin 3 → Fin 3 → ℝ)
      (p : 0 < (∫ v, testF 1 v) → ℝ),
      (∀ hn i, u hn i = (∫ v, v i * testF 1 v) / 8) ∧
      (∀ hn, Integrable
        (fun v => (v 0 - u hn 0) * (v 0 - u hn 0) * testF 1 v) volume) ∧
      (∀ hn, P hn 0 0 =
        2 * ∫ v, (v 0 - u hn 0) * (v 0 - u hn 0) * testF 1 v) ∧
      (∀ hn, p hn = (1 / 3 : ℝ) * (P hn 0 0 + P hn 1 1 + P hn 2 2)) := by
  have hvel := MathlibExt.Physics.velocity_moments testM testQ testF
    testM_pos testF_meas testF_nonneg testF_int testF_second
  obtain ⟨hρ, hJ, hs⟩ := hvel
  obtain ⟨u, P, p, hu, hP, hp⟩ := (hs 1).2.2.2
  refine ⟨u, P, p, ?_, ?_, ?_, ?_⟩
  · intro hn i
    have h2 : u hn i = (∫ v, v i * testF 1 v) / (∫ v, testF 1 v) := hu hn i
    rw [box_density_eight] at h2
    exact h2
  · intro hn
    exact (hP hn 0 0).1
  · intro hn
    have h2 : P hn 0 0 = testM 1 * ∫ v, (v 0 - u hn 0) * (v 0 - u hn 0) *
        testF 1 v := (hP hn 0 0).2
    rw [testM_one] at h2
    exact h2
  · intro hn
    have h2 : p hn = (1 / 3 : ℝ) * ∑ i, P hn i i := hp hn
    rw [Fin.sum_univ_three] at h2
    exact h2

end MathlibExtTest.Physics.VelocityMoments
