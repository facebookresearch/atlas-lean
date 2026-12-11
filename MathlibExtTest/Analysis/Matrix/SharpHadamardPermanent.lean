/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.SharpHadamardPermanent
import Mathlib.LinearAlgebra.Matrix.Notation

open Finset Matrix

namespace SharpHadamardPermanentTest

-- In dimension three the sharp coefficient is 2/√3, not Hadamard's determinant constant 1.
example (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : ∀ j, ∑ i, ‖A i j‖ ^ 2 = 1) :
    ‖A.permanent‖ ≤ 2 / Real.sqrt 3 := by
  have h := (sharp_hadamard_permanent (by decide : 0 < 3)).1 A
  have hd : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : 0 < (3 : ℝ)),
      Real.rpow_one, Real.sqrt_eq_rpow]
  norm_num [hA, Nat.factorial, hd] at h
  convert h using 1
  field_simp
  ring

-- The sharpness witness rules out every smaller coefficient, in every positive dimension.
example {n : ℕ} (hn : 0 < n) (K : ℝ) (h : ∀ A : Matrix (Fin n) (Fin n) ℂ,
    ‖A.permanent‖ ≤ K * ∏ j, Real.sqrt (∑ i, ‖A i j‖ ^ 2)) :
    (n.factorial : ℝ) / (n : ℝ) ^ ((n : ℝ) / 2) ≤ K := by
  let J : Matrix (Fin n) (Fin n) ℂ := of fun _ _ ↦ 1
  have ht := (sharp_hadamard_permanent hn).2
  have h' := h J
  change ‖J.permanent‖ = _ at ht
  rw [ht] at h'
  have p : 0 < ∏ j : Fin n, Real.sqrt (∑ i, ‖J i j‖ ^ 2) := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp [J, pow_pos (Real.sqrt_pos.mpr hn')]
  exact le_of_mul_le_mul_right h' p

-- Complex phase cancellation: the two permutation products are 1 and i², whereas the
-- product of the Euclidean column norms is 2.
example :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; Complex.I, 1]
    A.permanent = 0 ∧ (∏ j, Real.sqrt (∑ i, ‖A i j‖ ^ 2)) = 2 := by
  intro A
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro h
    have h' := congrArg (fun σ : Equiv.Perm (Fin 2) ↦ σ 0) h
    norm_num at h'
  have hu : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    symm
    apply eq_univ_of_card
    simp [hn, Fintype.card_perm]
  constructor
  · rw [permanent, hu]
    norm_num [A, hn, Fin.prod_univ_two]
  · norm_num [A, Fin.prod_univ_two, Fin.sum_univ_two, ← pow_two]

end SharpHadamardPermanentTest
