/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.UhlmannMajorization
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix MathlibExt.LinearAlgebra.Matrix.MajorizationWanted

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def K : M₂ := !![2, 0; 0, 0]
private noncomputable def W : M₂ := !![0, Complex.I; Complex.I, 0]

private theorem kHermitian : K.IsHermitian := by
  change Kᴴ = K
  ext i j
  fin_cases i <;> fin_cases j <;> simp [K, Matrix.conjTranspose_apply]

private theorem oneHermitian : (1 : M₂).IsHermitian := by
  change (1 : M₂)ᴴ = 1
  exact Matrix.conjTranspose_one

-- The imaginary phase matters: the transpose without conjugation would give `-1` here.
private theorem wUnitary : W ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Complex.star_def] <;>
      ring_nf <;> norm_num [Complex.I_sq]

private theorem conjugateK : W * K * Wᴴ = !![0, 0; 0, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [W, K, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.star_def] <;> ring_nf <;> norm_num [Complex.I_sq]

-- Mixing the spectrum `(2, 0)` with its phase-swapped copy gives `(1, 1)`.
private theorem identityMix :
    ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → M₂),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ unitaryGroup (Fin 2) ℂ) ∧
      (1 : M₂) = ∑ j, p j • (U j * K * (U j)ᴴ) := by
  refine ⟨2, fun _ => 1 / 2, ![1, W], fun _ => by norm_num,
    by norm_num [Fin.sum_univ_two], ?_, ?_⟩
  · intro j
    fin_cases j
    · exact (unitaryGroup (Fin 2) ℂ).one_mem
    · exact wUnitary
  · rw [Fin.sum_univ_two]
    change (1 : M₂) = (1 / 2 : ℝ) • (1 * K * (1 : M₂)ᴴ) + (1 / 2 : ℝ) • (W * K * Wᴴ)
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, conjugateK]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K, Matrix.add_apply, Matrix.smul_apply, Algebra.smul_def]

example (s : Finset (Fin 2)) :
    ∃ t : Finset (Fin 2), t.card = s.card ∧
      ∑ i ∈ s, oneHermitian.eigenvalues i ≤ ∑ i ∈ t, kHermitian.eigenvalues i :=
  ((majorize_iff_exists_sum_smul_unitary_conj oneHermitian kHermitian).mpr identityMix).2 s

-- The forward statement allows an empty matrix index: the finite mixture still has total one.
example (H K : Matrix (Fin 0) (Fin 0) ℝ) (hH : H.IsHermitian) (hK : K.IsHermitian) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (U : Fin k → Matrix (Fin 0) (Fin 0) ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ (∀ j, U j ∈ unitaryGroup (Fin 0) ℝ) ∧
        H = ∑ j, p j • (U j * K * (U j)ᴴ) := by
  apply (majorize_iff_exists_sum_smul_unitary_conj hH hK).mp
  refine ⟨by simp, fun s => ⟨s, rfl, ?_⟩⟩
  have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun i => Fin.elim0 i
  simp [hs]
