/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.LocalPerturbationAnalysis
import Domains.Biology.Dynamics.TuringPatterns
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Tests for local perturbation analysis -/

@[expose] public section

open Matrix Biology.LocalPerturbationAnalysis
open MathlibExt.Biology.Dynamics.PlanarStability (isHurwitz_iff_trace_neg_and_det_pos)
open MetaMathlibExt (jacobianMatrix)

-- Two slow species (active protein and actin) each have a local copy; the fast pool has none.
example (f : ℝ → ℝ → ℝ → ℝ) (c θ α ε kₙ kₛ u v F l L : ℝ) :
    vectorField (fun (p : ℝ × ℝ) z => (f p.1 z p.2 - c * θ * p.1, ε * (kₙ * p.1 - kₛ * p.2)))
      (fun p z => -f p.1 z p.2 + c * α) ((u, F), v, (l, L)) =
      ((f u v F - c * θ * u, ε * (kₙ * u - kₛ * F)), -f u v F + c * α,
        (f l v L - c * θ * l, ε * (kₙ * l - kₛ * L))) := rfl

-- A conservative solution with a nonzero pulse rate: counting the local amount breaks the law.
example (t : ℝ) : HasDerivAt (fun s : ℝ => ![s, 5 - s, 2 + s])
    (scalarField (fun _ _ => 1) (fun _ _ => -1) ![t, 5 - t, 2 + t]) t := by
  apply (conservative_reduction_iff (fun _ _ => 1) 5 id (fun s => 2 + s) t).2
  exact ⟨hasDerivAt_id t, (hasDerivAt_id' t).const_add 2⟩

-- For the conservative exchange f(u,v)=v-u at mass 2, the reduced rates have slopes -2 and -1.
-- In particular the conservation-induced zero eigenvalue of the ambient field disappears.
example : (0 : ℂ) ∉ spectrum ℂ ((jacobianMatrix (fun p : Fin 2 → ℝ =>
    ![2 - p 0 - p 0, 2 - p 0 - p 1]) ![1, 1]).map (algebraMap ℝ ℂ)) := by
  rw [mem_spectrum_onMass_iff (fun u v => v - u) 2 1 1 0]
  have h := hasDerivAt_id' (1 : ℝ)
  have hg : deriv (fun y : ℝ => 2 - y - y) 1 = -2 := by
    exact (((h.const_sub 2).fun_sub h).congr_deriv (by norm_num)).deriv
  have hl : deriv (fun y : ℝ => 2 - 1 - y) 1 = -1 := (h.const_sub (2 - 1)).deriv
  rw [hg, hl]
  norm_num

-- For these rates the pulse equilibria at 0 and 2 are attractive, separated by the repelling
-- root at 1. All have exactly the same background and the same fast pool.
private noncomputable def cubic (u v : ℝ) : ℝ := u * (1 - u) * (u - 2) + v

private theorem cubic_deriv (x v : ℝ) :
    HasDerivAt (fun y => cubic y v) (-3 * x ^ 2 + 6 * x - 2) x := by
  have h := hasDerivAt_id' x
  exact (((h.fun_mul (h.const_sub 1)).fun_mul (h.sub_const 2)).add_const v).congr_deriv (by ring)

private theorem backgroundJacobian :
    jacobianMatrix (fun y : Fin 2 → ℝ => ![cubic (y 0) (y 1), -(y 1)]) ![0, 0] =
      !![-2, 1; 0, -1] := by
  have hs : deriv (fun y : ℝ => y * (1 - y) * (y - 2)) 0 = -2 := by
    simpa [cubic] using (cubic_deriv 0 0).deriv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MetaMathlibExt.jacobianMatrix_apply, cubic, hs]

private theorem backgroundHurwitz : (!![-2, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHurwitz := by
  rw [isHurwitz_iff_trace_neg_and_det_pos]
  norm_num [Matrix.trace_fin_two, Matrix.det_fin_two]

private theorem stableCubic (l : ℝ) (hl : l = 0 ∨ l = 2) :
    scalarField cubic (fun _ v => -v) ![0, 0, l] = 0 ∧
      (jacobianMatrix (scalarField cubic (fun _ v => -v)) ![0, 0, l]).IsHurwitz := by
  rw [stable_equilibrium_iff, backgroundJacobian, (cubic_deriv l 0).deriv]
  rcases hl with rfl | rfl <;> norm_num [cubic, backgroundHurwitz]

example : Polarizable {x | scalarField cubic (fun _ v => -v) x = 0 ∧
    (jacobianMatrix (scalarField cubic (fun _ v => -v)) x).IsHurwitz} := by
  refine ⟨⟨![0, 0, 0], stableCubic 0 (Or.inl rfl), rfl⟩,
    ⟨![0, 0, 2], stableCubic 2 (Or.inr rfl), ?_⟩⟩
  change (2 : ℝ) ≠ 0
  norm_num

-- A neutral homogeneous equilibrium need not belong to the unstable set.
example : OnlyGlobalStable ({![0, 0, 0]} : Set (Fin 3 → ℝ)) ∧
    ¬ AllGlobalUnstable {![0, 0, 0]} ∅ := by
  simp [OnlyGlobalStable, AllGlobalUnstable]

example : scalarField cubic (fun _ v => -v) ![0, 0, 1] = 0 ∧
    ∃ z ∈ spectrum ℂ ((jacobianMatrix (scalarField cubic (fun _ v => -v)) ![0, 0, 1]).map
      (algebraMap ℝ ℂ)), 0 < z.re := by
  constructor
  · rw [scalarField_eq_zero_iff]; norm_num [cubic]
  · rw [jacobianMatrix_scalarField, backgroundJacobian, growing_pulse_iff backgroundHurwitz,
      (cubic_deriv 1 0).deriv]
    norm_num

-- No infinitesimal Turing mode detects the finite-amplitude stable state at l = 2.
example (k : ℝ) : ¬ MathlibExt.Biology.Dynamics.TuringPatterns.IsUnstableMode
    (!![-2, 1; 0, -1]) 0 1 k := by
  rw [MathlibExt.Biology.Dynamics.TuringPatterns.isUnstableMode_iff_dispersionDet_neg
    ((isHurwitz_iff_trace_neg_and_det_pos _).mp backgroundHurwitz).1 le_rfl zero_le_one]
  simp [MathlibExt.Biology.Dynamics.TuringPatterns.dispersionDet, Matrix.det_fin_two]
  nlinarith [sq_nonneg k]

-- With f(u,v)=u+v and g(u,v)=-3u-2v the background has trace -1 and determinant 1.
-- At the zero background l'=l: the full equilibrium exists, but none is linearly stable.
example :
    let W := fun p : Fin 2 → ℝ => ![p 0 + p 1, -3 * p 0 - 2 * p 1]
    let F := scalarField (· + ·) (fun u v => -3 * u - 2 * v)
    let E := {x | F x = 0}
    let S := {x | x ∈ E ∧ (jacobianMatrix F x).IsHurwitz}
    let U := {x | x ∈ E ∧ ∃ z ∈ spectrum ℂ ((jacobianMatrix F x).map (algebraMap ℝ ℂ)), 0 < z.re}
    (jacobianMatrix W 0).IsHurwitz ∧ (0 : Fin 3 → ℝ) ∈ E ∧
      S = ∅ ∧ ¬ OnlyGlobalStable S ∧ AllGlobalUnstable E U := by
  intro W F E S U
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; -3, -2]
  have hW : W = fun x => J *ᵥ x := by
    funext x i
    fin_cases i <;> simp [W, J, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hF : F = fun x => pulseBlock J 1 1 *ᵥ x := by
    funext x i
    fin_cases i <;>
      simp [F, scalarField, vectorField, pulseBlock, J, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      <;> ring
  have hJ : J.IsHurwitz := by
    rw [isHurwitz_iff_trace_neg_and_det_pos]
    norm_num [J, Matrix.trace_fin_two, Matrix.det_fin_two]
  have hDF (x) : jacobianMatrix F x = pulseBlock J 1 1 := by
    rw [hF, MetaMathlibExt.jacobianMatrix_fun_mulVec]
  have hS : S = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hs : (jacobianMatrix F x).IsHurwitz := hx.2
    rw [hDF, isHurwitz_pulseBlock_iff] at hs
    exact (not_lt_of_ge zero_le_one) hs.2
  refine ⟨?_, ?_, hS, ?_, ?_⟩
  · rwa [hW, MetaMathlibExt.jacobianMatrix_fun_mulVec]
  · exact (congrFun hF 0).trans (Matrix.mulVec_zero _)
  · simp [hS, OnlyGlobalStable]
  · intro x hx _
    refine ⟨hx, ?_⟩
    rw [hDF, growing_pulse_iff hJ]
    exact zero_lt_one

-- A zero local slope is neither strictly stable nor strictly growing.
example (b : ℝ) : ¬ (pulseBlock !![-2, 1; 0, -1] 0 b).IsHurwitz ∧
    ¬ ∃ z ∈ spectrum ℂ ((pulseBlock !![-2, 1; 0, -1] 0 b).map (algebraMap ℝ ℂ)), 0 < z.re := by
  rw [isHurwitz_pulseBlock_iff, growing_pulse_iff backgroundHurwitz]
  simp
