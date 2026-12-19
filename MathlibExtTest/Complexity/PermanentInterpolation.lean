/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PermanentInterpolation
import Mathlib.Algebra.Field.ZMod

universe u

open Matrix.PermanentInterpolation Finset

-- The reduction does not require independent oracle values. With zero direction, every query
-- is the very same matrix. There is still an exact answer if the oracle is correct at that point.
example {F : Type*} [Field F] {n : ℕ} (t : Fin (n + 1) ↪ Fˣ)
    (A : Matrix (Fin n) (Fin n) F) (O : Matrix (Fin n) (Fin n) F → F) (h : O A = A.permanent) :
    estimate t O A 0 = A.permanent := estimate_eq t O A 0 (by simpa using h)

-- A single interpolation value suffices in dimension zero, even in characteristic two.
example (O : Matrix (Fin 0) (Fin 0) (ZMod 2) → ZMod 2) (A R) :
    estimate (n := 0) ⟨fun _ ↦ 1, fun _ _ _ ↦ Fin.ext (by omega)⟩ O A R = O (A + R) := by
  let t : Fin 1 ↪ (ZMod 2)ˣ := ⟨fun _ ↦ 1, fun _ _ _ ↦ Fin.ext (by omega)⟩
  change estimate t O A R = O (A + R)
  have he (i : Fin 1) : (t i : ZMod 2) = 1 := rfl
  simp [estimate, he]

-- Even if a wrong answer is concentrated on one particular matrix, the same target-uniform
-- probability guarantee follows without any restriction on where the bad matrix lies.
example {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (t : Fin (n + 1) ↪ Fˣ)
    (B A : Matrix (Fin n) (Fin n) F) :
    (univ.filter fun R ↦ estimate t (fun M ↦ if M = B then M.permanent + 1 else M.permanent)
      A R ≠ A.permanent).dens ≤ (n + 1 : ℚ≥0) * ({B} : Finset _).dens := by
  apply (failure_density_le ..).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply dens_le_dens
  intro M hM
  by_contra h
  have hne : M ≠ B := fun he ↦ h (mem_singleton.mpr he)
  simpa [hne] using (mem_filter.mp hM).2

-- Six ternary vote levels already reduce the error below one third. The combined answer reads
-- the one-line estimator only at the `3 ^ 6` sampled directions.
example {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ} (hn : 3 ≤ n)
    (hq : 3 * n < Fintype.card F) (O : Matrix (Fin n) (Fin n) F → F)
    (he : (univ.filter fun M ↦ O M ≠ M.permanent).dens ≤ 1 / (3 * (n : ℚ≥0))) :
    ∃ (t : Fin (n + 1) ↪ Fˣ) (combine : (Fin (3 ^ 6) → F) → F),
      ∀ A, (univ.filter fun z : Fin (3 ^ 6) → Matrix (Fin n) (Fin n) F =>
        combine (fun k => estimate t O A (z k)) ≠ A.permanent).dens ≤ 1 / 3 := by
  obtain ⟨t, base⟩ := exists_nodes_failure_le_four_ninths hn hq O he
  obtain ⟨combine, bound⟩ := exists_amplified_estimator (F := F) (n := n) 6
  refine ⟨t, combine, fun A => (bound t O A (base A)).trans ?_⟩
  change ((4 / 9 : ℚ≥0) * (76 / 81) ^ 6 : ℚ) ≤ (1 / 3 : ℚ≥0)
  push_cast
  decide +kernel
