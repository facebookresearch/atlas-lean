/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RosatiNormAndCharacteristicRootsForCMQuasiendomorphisms

#print axioms MathlibExt.NumberTheory.rosati_norm_and_characteristic_roots_for_cm_quasiendomorphisms

open MathlibExt.NumberTheory QuadraticAlgebra in
/-- With `τ = i` (`a = -1`, `b = 0`), the theorem's denominator clause at `d = 1` computes the
index of multiplication by `1 + ω` as its norm, `2`. -/
example : cmPeriodIndex (⟨1, 1⟩ : QuadraticAlgebra ℤ (-1) 0) = 2 := by
  let u : QuadraticAlgebra ℤ (-1) 0 := ⟨1, 1⟩
  let inc := QuadraticAlgebra.mapRingHom (Int.castRingHom ℚ) (-1 : ℤ) 0
  let ξ := (QuadraticAlgebra.baseChangeEquiv ℚ (-1 : ℤ) 0).symm (inc u)
  have hz : QuadraticAlgebra.baseChangeEquiv ℚ (-1 : ℤ) 0 ξ = inc u :=
    (QuadraticAlgebra.baseChangeEquiv ℚ (-1 : ℤ) 0).apply_symm_apply _
  have h := (rosati_norm_and_characteristic_roots_for_cm_quasiendomorphisms (-1) 0 Complex.I
    (by simp) (by simp) ξ).2.2.2.2.2.2.2.2 1 u one_pos (by rw [hz, Nat.cast_one, one_smul])
  rw [hz] at h
  have n : (inc u).norm = 2 := by norm_num [inc, u, norm_def]
  rw [n] at h
  norm_num at h
  exact_mod_cast h.symm
