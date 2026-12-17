/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.Cdc42TotalMassConservation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

/-! # Tests for bulk-surface Cdc42 mass conservation -/

namespace DomainsTest.Biology.Dynamics.Cdc42TotalMassConservation

open Domains.Biology.Dynamics.Cdc42BulkSurface WantedExt.Biology.Cdc42BulkSurfaceWanted
open MathlibExt.Analysis.PDE.LaplaceMaximumPrinciple

-- On the ball of radius two, G = 6t + ‖x‖² gains mass at bulk density 6, while the
-- membrane loses it at area density 4. A nonzero reaction also transfers mass from I to A.
example (t : ℝ) : HasDerivAt (totalMass 2 (fun s x => 6 * s + ‖x‖ ^ 2)
    (fun s _ => s) (fun s _ => -5 * s)) 0 t := by
  have hconst (c : ℝ) (x : Space) : surfaceLaplacian 2 (fun _ => c) x = 0 := by
    simp [surfaceLaplacian, iteratedFDeriv_const_of_ne two_ne_zero]
  apply totalMass_hasDerivAt_zero 2 1 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    Set.univ isOpen_univ _ _ _ _ _ _ (fun _ _ => 1) (fun _ _ _ => -4) _ _ _ _ t (Set.mem_univ t)
  · unfold Function.uncurry
    exact ((contDiff_const.mul contDiff_fst).add
      ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffOn
  · exact contDiff_fst.contDiffOn
  · exact (contDiff_const.mul contDiff_fst).contDiffOn
  · intro s _ x _
    have hl := (contDiffAt_const (c := 6 * s)).laplacian_add
      ((contDiff_norm_sq ℝ (n := 2)).contDiffAt (x := x))
    simp only [InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add, laplacian_norm_sq,
      finrank_euclideanSpace_fin, Nat.cast_ofNat, Pi.add_def] at hl
    norm_num [hl]
    simpa using ((hasDerivAt_id s).const_mul 6)
  · intro s _ x hx
    have hn := mem_sphere_zero_iff_norm.mp hx
    norm_num [fderiv_const_add, fderiv_norm_sq_apply, innerSL_apply_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn]
  · intro s _ x _
    simpa [hconst] using hasDerivAt_id' s
  · intro s _ x _
    norm_num [hconst]
    simpa using (hasDerivAt_id s).const_mul (-5)

-- With no reaction or exchange, a linear angular mode decays by surface diffusion alone.
-- Its pointwise time derivative need not vanish even though its area integral is conserved.
example (L : Space →L[ℝ] ℝ) (t : ℝ) : HasDerivAt
    (totalMass 1 (fun _ _ => 0) (fun s x => Real.exp (-2 * s) * L x) (fun _ _ => 0)) 0 t := by
  have hmode (M : Space →L[ℝ] ℝ) (x : Space) : surfaceLaplacian 1 M x = -2 * M x := by
    have hd : fderiv ℝ M = fun _ => M := funext (fun _ => M.fderiv)
    simp [surfaceLaplacian, InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_two_apply, hd]
  apply totalMass_hasDerivAt_zero 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    Set.univ isOpen_univ _ _ _ contDiffOn_const _ contDiffOn_const
    (fun _ _ => 0) (fun _ _ _ => 0) _ _ _ _ t (Set.mem_univ t)
  · unfold Function.uncurry
    fun_prop
  · intro s _ x _
    simpa using hasDerivAt_const s (0 : ℝ)
  · simp
  · intro s _ x _
    change HasDerivAt (fun u => Real.exp (-2 * u) * L x)
      (0 + 1 * surfaceLaplacian 1 (Real.exp (-2 * s) • L : Space →L[ℝ] ℝ) x) s
    rw [hmode]
    convert (((hasDerivAt_id s).const_mul (-2)).exp.mul_const (L x)) using 1 <;> simp [smul_eq_mul]
    ring
  · intro s _ x _
    simpa [surfaceLaplacian, iteratedFDeriv_const_of_ne two_ne_zero] using
      hasDerivAt_const s (0 : ℝ)

end DomainsTest.Biology.Dynamics.Cdc42TotalMassConservation
