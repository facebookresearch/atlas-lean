/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.Polynomial.LalinSmyth
import Mathlib.Tactic.Ring

namespace LalinSmythTest
open Polynomial

-- h=X-i has a boundary root and is not real. Its conjugate reversal is 1+iX,
-- not 1-iX. Both the boundary factor and the complex phase are allowed.
example : ∀ w ∈ (X ^ 2 * (X - C Complex.I) + C Complex.I * (1 + C Complex.I * X) : ℂ[X]).roots,
    ‖w‖ = 1 := by
  let h := (X - C Complex.I : ℂ[X])
  let p : ℂ[X] := X ^ 2 * h + C Complex.I * (1 + C Complex.I * X)
  have dh : h.natDegree = 1 := natDegree_X_sub_C _
  have dg : (X ^ 2 * h).natDegree = 3 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _), natDegree_X_pow, dh]
  have dr : (C Complex.I * (1 + C Complex.I * X) : ℂ[X]).natDegree ≤ 1 := by
    grw [natDegree_C_mul_le, natDegree_add_le, natDegree_C_mul_le]; simp
  have dp : p.natDegree = 3 := by
    exact (natDegree_add_eq_left_of_natDegree_lt (dg ▸ (by omega :
      (C Complex.I * (1 + C Complex.I * X) : ℂ[X]).natDegree < 3))).trans dg
  apply (lalin_smyth_unimodularity p (by omega)).mpr
  refine ⟨h, Complex.I, X_sub_C_ne_zero _, by omega, ?_, Complex.norm_I, ?_⟩
  · intro w hw; rw [show h.roots = {Complex.I} from roots_X_sub_C _] at hw
    simp [Multiset.mem_singleton.mp hw]
  · rw [dp, dh]; change _ = X ^ 2 * h + C Complex.I * _
    have rev : h.reverse.map (starRingEnd ℂ) = 1 + C Complex.I * X := by
      change (reflect h.natDegree (X - C Complex.I)).map _ = _
      rw [dh, reflect_sub, reflect_one_X, reflect_C]; simp
    rw [rev]

-- A root at zero can lower the actual degree of the reversed witness. Here h=X²,
-- h*=1, and the represented polynomial is X⁵-1 (the degree gap is three).
example : ∀ w ∈ (X ^ 5 - 1 : ℂ[X]).roots, ‖w‖ = 1 := by
  let p := (X ^ 5 - 1 : ℂ[X])
  have dp : p.natDegree = 5 := by simpa [p] using natDegree_X_pow_sub_C (n := 5) (1 : ℂ)
  apply (lalin_smyth_unimodularity p (by omega)).mpr
  refine ⟨X ^ 2, -1, pow_ne_zero _ X_ne_zero, by simp [dp], ?_, by simp, ?_⟩
  · intro w hw; simp at hw; simp [hw]
  · rw [dp, natDegree_X_pow]; change _ = X ^ 3 * X ^ 2 + C (-1) * (X ^ 2 : ℂ[X]).reverse.map _
    have rev : (X ^ 2 : ℂ[X]).reverse = 1 := by simp [reverse, reflect_monomial]
    rw [rev]; simp [p, ← pow_add]; ring

-- The converse also applies to a nonmonic polynomial with a repeated complex unit root.
example : let p := C Complex.I * (X - C Complex.I) ^ 2
    ∃ (h : ℂ[X]) (ε : ℂ), h ≠ 0 ∧ h.natDegree < p.natDegree ∧
      (∀ w ∈ h.roots, ‖w‖ ≤ 1) ∧ ‖ε‖ = 1 ∧
      p = X ^ (p.natDegree - h.natDegree) * h + C ε * h.reverse.map (starRingEnd ℂ) := by
  let p := C Complex.I * (X - C Complex.I) ^ 2
  have deg : p.natDegree = 2 := by
    simp only [p, natDegree_C_mul Complex.I_ne_zero, natDegree_pow, natDegree_X_sub_C, mul_one]
  apply (lalin_smyth_unimodularity p (by omega)).mp
  intro w hw
  change w ∈ (C Complex.I * (X - C Complex.I) ^ 2).roots at hw
  rw [roots_C_mul _ Complex.I_ne_zero, roots_pow, roots_X_sub_C] at hw
  simpa using (show w = Complex.I by simpa using hw) ▸ Complex.norm_I

end LalinSmythTest
