/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.CommunityInvasion.Diffusion
import Domains.Biology.Ecology.CommunityInvasion.DiscreteAverages
import Domains.Biology.Ecology.CommunityInvasion.Limits
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Regression checks for attracting subcommunity definitions -/

open MeasureTheory Set Filter Domains.Biology.Ecology.CommunityInvasion
open scoped NNReal Topology

private noncomputable def adult : State 2 1 := (![2, 0], ![7])
private noncomputable def juvenile : State 2 1 := (![1, 0], ![8])
private noncomputable def emptyState : State 2 1 := (![0, 0], ![9])
private def residents : Finset (Fin 2) := {0}

-- A missing resident lies in the relative boundary; a positive outsider cannot lie there.
example : adult ∈ face residents ∧ emptyState ∈ boundaryFace residents ∧
    adult ∉ boundaryFace residents ∧ adult ∉ face (∅ : Finset (Fin 2)) := by
  have ha : adult ∈ face residents := by
    rw [mem_face_iff]
    intro i
    fin_cases i <;> norm_num [residents, adult]
  refine ⟨ha, ?_, fun h => h.2 ha, ?_⟩
  · refine ⟨fun i _ => by fin_cases i <;> simp [emptyState], ?_⟩
    intro h
    have h0 := h.2 (0 : Fin 2) (by simp [residents])
    norm_num [emptyState] at h0
  · intro h
    have h0 := h.1 (0 : Fin 2) (by simp)
    norm_num [adult] at h0

private noncomputable def atom (z : State 2 1) : ProbabilityMeasure (State 2 1) :=
  ⟨Measure.dirac z, Measure.dirac.isProbabilityMeasure⟩

private theorem atom_face {z : State 2 1} (h : z ∈ face residents) :
    ((atom z : ProbabilityMeasure (State 2 1)) : Measure (State 2 1)) (face residents) = 1 :=
  Measure.dirac_apply_of_mem h

-- Testing only the ergodic inputs is not enough: another stationary law on the very same face
-- can admit an outsider, even though the selected ergodic law rejects it.
open Classical in
example : ¬ Attracting (fun μ => μ = atom adult ∨ μ = atom juvenile)
    (fun μ => μ = atom adult) (fun μ _ => if μ = atom juvenile then 1 else -1) residents := by
  classical
  intro h
  have hm : juvenile ∈ face residents := by
    rw [mem_face_iff]
    intro i
    fin_cases i <;> norm_num [residents, juvenile]
  have hi : (1 : Fin 2) ∉ residents := by decide
  have hr := h.2.1 (atom juvenile) ⟨Or.inr rfl, atom_face hm⟩ 1 hi
  norm_num at hr

-- A positive outsider on the relative boundary does not establish persistence of the residents.
open Classical in
example : ¬ Attracting (fun μ => μ = atom adult ∨ μ = atom emptyState)
    (fun μ => μ = atom adult)
    (fun μ i => if μ = atom emptyState then if i = 0 then 0 else 1 else -1) residents := by
  intro h
  have hm : emptyState ∈ boundaryFace residents := by
    refine ⟨fun i _ => by fin_cases i <;> simp [emptyState], ?_⟩
    intro hface
    have h0 := hface.2 (0 : Fin 2) (by simp [residents])
    norm_num [emptyState] at h0
  obtain ⟨i, hi, hr⟩ := h.2.2 ⟨0, by simp [residents]⟩ (atom emptyState)
    ⟨Or.inr rfl, Measure.dirac_apply_of_mem hm⟩
  have he : i = 0 := Finset.mem_singleton.mp hi
  subst i
  norm_num at hr

-- With a constant occupation law, making the outsider rate disagree with it blocks assignment.
example : ¬ Assigned (fun _ => True) (fun _ _ => (-1 : ℝ)) residents
    (fun _ : ℕ => atom adult) (fun _ _ => 0) := by
  intro h
  have ht : Tendsto id (atTop : Filter ℕ) atTop := tendsto_id
  have hr := h.2.2 id (atom adult) ht tendsto_const_nhds 1 (by decide)
  have hz := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) hr
  norm_num at hz

-- Observation zero is an outlier, and averaging distinct visits instead of counting repeats
-- would give 4 rather than 3 for observations 1, 1, 7.
example : ∫ x : ℝ, x ∂(discreteOccupation (fun
    | 0 => (100 : ℝ)
    | 1 | 2 => 1
    | _ => 7) 2 : Measure ℝ) = 3 := by
  rw [integral_discreteOccupation]
  norm_num [Fin.sum_univ_succ]

private def oscillatingRate (t : ℕ) (_ : Fin 1) : ℝ := if Even t then -1 else -3

-- The worst subsequential rate is -1, not the best subsequential rate -3.
example : ExponentialOutsiders (∅ : Finset (Fin 1)) 1 oscillatingRate ∧
    ¬ ExponentialOutsiders (∅ : Finset (Fin 1)) 2 oscillatingRate := by
  have upper : limsup (fun t => (oscillatingRate t 0 : EReal)) atTop ≤ ((-1 : ℝ) : EReal) := by
    rw [Filter.limsup_eq]
    apply sInf_le
    exact Eventually.of_forall fun t => EReal.coe_le_coe_iff.mpr (by
      by_cases h : Even t <;> norm_num [oscillatingRate, h])
  have lower : ((-1 : ℝ) : EReal) ≤ limsup (fun t => (oscillatingRate t 0 : EReal)) atTop := by
    rw [Filter.limsup_eq]
    apply le_sInf
    intro a ha
    obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp ha
    have he : Even (2 * s) := ⟨s, by omega⟩
    simpa [oscillatingRate, he] using hs (2 * s) (by omega)
  refine ⟨fun i _ => ?_, fun h => ?_⟩
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa using upper
  · have h' := lower.trans (h 0 (by simp))
    have hreal : (-1 : ℝ) ≤ -2 := EReal.coe_le_coe_iff.mp h'
    norm_num at hreal

private noncomputable def diffusion : Diffusion 1 1 :=
  ⟨fun _ _ => 50, fun _ _ => 3, fun _ _ => -5, fun _ _ => 4, !![1, 2; 3, 4]⟩

private noncomputable def sample : State 1 1 := (fun _ => 2, fun _ => 7)

-- The mixing matrix is not symmetric: column 0 has squared norm 10, not the row norm 5.
-- The noise multiplier of the log correction is squared, and is not multiplied by density.
example : covariance diffusion 0 0 = 10 ∧ logDrift diffusion 0 sample = 5 := by
  have h : covariance diffusion 0 0 = 10 := by
    rw [covariance_diag]
    change (∑ j : Fin 2, diffusion.Γ j 0 ^ 2) = 10
    rw [Fin.sum_univ_two]
    norm_num [diffusion]
  refine ⟨h, ?_⟩
  change (50 : ℝ) - covariance diffusion 0 0 * 3 ^ 2 / 2 = 5
  rw [h]
  norm_num

-- Flattening places the species first. The auxiliary coefficient does not use species density.
example : drift diffusion sample (Fin.castAdd 1 0) = 100 ∧
    drift diffusion sample (Fin.natAdd 1 0) = -5 ∧
    amplitude diffusion sample (Fin.castAdd 1 0) = 6 ∧
    amplitude diffusion sample (Fin.natAdd 1 0) = 4 := by
  simp only [drift, amplitude, Fin.append_left, Fin.append_right]
  norm_num [diffusion, sample]

private noncomputable def xy (x : Ambient 1 1) : ℝ := x 0 * x 1

private theorem fderiv_xy_single (x : Ambient 1 1) (i : Fin 2) :
    fderiv ℝ xy x (Pi.single i 1) =
      x 0 * ((Pi.single i (1 : ℝ) : Ambient 1 1) 1) +
        x 1 * ((Pi.single i (1 : ℝ) : Ambient 1 1) 0) := by
  let E (j : Fin 2) : Ambient 1 1 →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h : HasFDerivAt xy (x 0 • E 1 + x 1 • E 0) x := (E 0).hasFDerivAt.mul (E 1).hasFDerivAt
  rw [h.fderiv]
  simp [E]

private theorem xy_partial_zero : (fun x : Ambient 1 1 => fderiv ℝ xy x (Pi.single 0 1)) =
    fun x => x 1 := by
  funext x
  rw [fderiv_xy_single]
  norm_num [Pi.single_apply]

private theorem xy_partial_one : (fun x : Ambient 1 1 => fderiv ℝ xy x (Pi.single 1 1)) =
    fun x => x 0 := by
  funext x
  rw [fderiv_xy_single]
  norm_num [Pi.single_apply]

private theorem fderiv_coordinate (j : Fin 2) (x : Ambient 1 1) :
    fderiv ℝ (fun w : Ambient 1 1 => w j) x = ContinuousLinearMap.proj j :=
  (ContinuousLinearMap.proj j : Ambient 1 1 →L[ℝ] ℝ).hasFDerivAt.fderiv

-- The mixed derivative sees both ordered covariance entries. Dropping one would give 858.
example : generator diffusion xy sample = 1026 := by
  have hd0 : drift diffusion sample 0 = 100 := by
    change drift diffusion sample (Fin.castAdd 1 0) = _
    rw [drift, Fin.append_left]
    norm_num [sample, diffusion]
  have hd1 : drift diffusion sample 1 = -5 := by
    change drift diffusion sample (Fin.natAdd 1 0) = _
    rw [drift, Fin.append_right]
    rfl
  have ha0 : amplitude diffusion sample 0 = 6 := by
    change amplitude diffusion sample (Fin.castAdd 1 0) = _
    rw [amplitude, Fin.append_left]
    norm_num [sample, diffusion]
  have ha1 : amplitude diffusion sample 1 = 4 := by
    change amplitude diffusion sample (Fin.natAdd 1 0) = _
    rw [amplitude, Fin.append_right]
    rfl
  have hx0 : coordinates sample 0 = 2 := by
    change coordinates sample (Fin.castAdd 1 0) = _
    rw [coordinates, Fin.append_left]
    rfl
  have hx1 : coordinates sample 1 = 7 := by
    change coordinates sample (Fin.natAdd 1 0) = _
    rw [coordinates, Fin.append_right]
    rfl
  have h01 : covariance diffusion 0 1 = 14 := by
    unfold covariance
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [diffusion]
  have h10 : covariance diffusion 1 0 = 14 := by
    unfold covariance
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num [diffusion]
  unfold generator
  change (∑ i : Fin 2, drift diffusion sample i *
      fderiv ℝ xy (coordinates sample) (Pi.single i 1)) +
    (1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2,
      amplitude diffusion sample i * amplitude diffusion sample j * covariance diffusion i j *
        fderiv ℝ (fun w => fderiv ℝ xy w (Pi.single i 1)) (coordinates sample) (Pi.single j 1)) = _
  simp only [Fin.sum_univ_two, hd0, hd1, ha0, ha1, h01, h10]
  rw [(congrFun xy_partial_zero (coordinates sample)).trans hx1,
    (congrFun xy_partial_one (coordinates sample)).trans hx0]
  rw [xy_partial_zero, xy_partial_one, fderiv_coordinate, fderiv_coordinate]
  norm_num [ContinuousLinearMap.proj_apply, Pi.single_apply]

private noncomputable def auxiliaryDiffusion : Diffusion 1 2 :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 1, !![1, 0, 0; 0, 2, 0; 0, 0, 3]⟩

private noncomputable def auxiliarySquares (z : Ambient 1 2) : ℝ := z 1 * z 1 + z 2 * z 2

private theorem fderiv_auxiliarySquares (z : Ambient 1 2) (j : Fin 3) :
    fderiv ℝ auxiliarySquares z (Pi.single j 1) =
      2 * z 1 * ((Pi.single j 1 : Ambient 1 2) 1) +
        2 * z 2 * ((Pi.single j 1 : Ambient 1 2) 2) := by
  let E (j : Fin 3) : Ambient 1 2 →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have h (j : Fin 3) : HasFDerivAt (fun w : Ambient 1 2 => w j * w j)
      (z j • E j + z j • E j) z := (E j).hasFDerivAt.mul (E j).hasFDerivAt
  have ha : HasFDerivAt auxiliarySquares
      ((z 1 • E 1 + z 1 • E 1) + (z 2 • E 2 + z 2 • E 2)) z := (h 1).add (h 2)
  rw [ha.fderiv]
  simp [E, two_mul, add_mul]

private theorem fderiv_doubleAux (i : Fin 3) (z : Ambient 1 2) :
    fderiv ℝ (fun w : Ambient 1 2 => (2 : ℝ) * w i) z =
      (2 : ℝ) • (ContinuousLinearMap.proj i : Ambient 1 2 →L[ℝ] ℝ) :=
  ((2 : ℝ) • (ContinuousLinearMap.proj i : Ambient 1 2 →L[ℝ] ℝ)).hasFDerivAt.fderiv

-- Auxiliary coordinates have different noise variances, 4 and 9. Reusing the last
-- covariance column for both diagonal second derivatives would give 9 instead of 13.
example : generator auxiliaryDiffusion auxiliarySquares (0 : State 1 2) = 13 := by
  let z : State 1 2 := 0
  have d0 : drift auxiliaryDiffusion z 0 = 0 := by
    change drift auxiliaryDiffusion z (Fin.castAdd 2 0) = _
    rw [drift, Fin.append_left]
    simp [auxiliaryDiffusion]
  have d1 : drift auxiliaryDiffusion z 1 = 0 := by
    change drift auxiliaryDiffusion z (Fin.natAdd 1 (0 : Fin 2)) = _
    rw [drift, Fin.append_right]
    rfl
  have d2 : drift auxiliaryDiffusion z 2 = 0 := by
    change drift auxiliaryDiffusion z (Fin.natAdd 1 (1 : Fin 2)) = _
    rw [drift, Fin.append_right]
    rfl
  have a0 : amplitude auxiliaryDiffusion z 0 = 0 := by
    change amplitude auxiliaryDiffusion z (Fin.castAdd 2 0) = _
    rw [amplitude, Fin.append_left]
    simp [auxiliaryDiffusion]
  have a1 : amplitude auxiliaryDiffusion z 1 = 1 := by
    change amplitude auxiliaryDiffusion z (Fin.natAdd 1 (0 : Fin 2)) = _
    rw [amplitude, Fin.append_right]
    rfl
  have a2 : amplitude auxiliaryDiffusion z 2 = 1 := by
    change amplitude auxiliaryDiffusion z (Fin.natAdd 1 (1 : Fin 2)) = _
    rw [amplitude, Fin.append_right]
    rfl
  have h₁ : (fun w : Ambient 1 2 => fderiv ℝ auxiliarySquares w (Pi.single 1 1)) =
      fun w => 2 * w 1 := by
    funext w
    rw [fderiv_auxiliarySquares]
    norm_num [Pi.single_apply]
  have h₂ : (fun w : Ambient 1 2 => fderiv ℝ auxiliarySquares w (Pi.single 2 1)) =
      fun w => 2 * w 2 := by
    funext w
    rw [fderiv_auxiliarySquares]
    norm_num [Pi.single_apply]
  have cov1 : covariance auxiliaryDiffusion 1 1 = 4 := by
    rw [covariance_diag]
    change (∑ j : Fin 3, auxiliaryDiffusion.Γ j 1 ^ 2) = _
    norm_num [auxiliaryDiffusion, Fin.sum_univ_succ]
  have cov2 : covariance auxiliaryDiffusion 2 2 = 9 := by
    rw [covariance_diag]
    change (∑ j : Fin 3, auxiliaryDiffusion.Γ j 2 ^ 2) = _
    norm_num [auxiliaryDiffusion, Fin.sum_univ_succ]
  change (∑ i : Fin 3, drift auxiliaryDiffusion z i *
      fderiv ℝ auxiliarySquares (coordinates z) (Pi.single i 1)) +
    (1 / 2 : ℝ) * (∑ i : Fin 3, ∑ j : Fin 3,
      amplitude auxiliaryDiffusion z i * amplitude auxiliaryDiffusion z j *
        covariance auxiliaryDiffusion i j *
        fderiv ℝ (fun w => fderiv ℝ auxiliarySquares w (Pi.single i 1))
          (coordinates z) (Pi.single j 1)) = _
  simp only [Fin.sum_univ_three, d0, d1, d2, a0, a1, a2, h₁, h₂, fderiv_doubleAux,
    smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, cov1, cov2]
  norm_num [Pi.single_apply]
