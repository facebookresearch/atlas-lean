/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.CyclicUnambiguousDiscrimination

noncomputable section
open Matrix PhyslibExt.QuantumInfo.CyclicUnambiguousDiscrimination
open MathlibExt.LinearAlgebra.Matrix.CirculantSpectrum
open scoped Matrix ComplexOrder
namespace PhyslibExtTest.QuantumInfo.CyclicUnambiguousDiscrimination

/-- Cyclic signal labels. -/
private abbrev I := ZMod 4
/-- Computational basis including the unused level. -/
private abbrev A := Option I
/-- The four nonzero Fourier amplitudes in the signal span. -/
private def c (i : I) : ℝ := ![1 / 5, 2 / 5, 2 / 5, 4 / 5] i
/-- A four-label complex orbit in five ambient dimensions; `none` is never populated. -/
private def state (j : I) : Ket A where
  vec a := a.elim 0 (fun k ↦ c k * fourierMatrix 4 k j)
  normalized' := by
    rw [Fintype.sum_option]; simp [fourierMatrix, fourierVec, ZMod.stdAddChar_apply]
    change ∑ k : Fin 4, (c k) ^ 2 = 1
    norm_num [c, Fin.sum_univ_four]
/-- The unitary generator phases. -/
private abbrev phase (a : A) : ℂ := a.elim 1 (fun k ↦ ZMod.stdAddChar k)
/-- Diagonal unitary generating the signals. -/
private def U : unitaryGroup A ℂ := ⟨diagonal phase, by
  rw [mem_unitaryGroup_iff]; change diagonal phase * (diagonal phase)ᴴ = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal]; ext a b; by_cases ab : a = b
  · subst b; simp only [diagonal_apply_eq, Matrix.one_apply_eq]
    cases a with
    | none => simp [phase]
    | some a => simp [phase, ZMod.stdAddChar_apply, Complex.mul_conj']
  · simp [ab]⟩
private lemma pow_U (j : ℕ) : (U ^ j).val = diagonal (fun a ↦ phase a ^ j) := by
  change (diagonal phase) ^ j = _; rw [diagonal_pow]; rfl
private lemma phase_pow (k : I) (j : ℕ) :
    (ZMod.stdAddChar k) ^ j = ZMod.stdAddChar (k * (j : I)) := by
  rw [← AddChar.map_nsmul_eq_pow]; congr 1; simp [nsmul_eq_mul, mul_comm]
private lemma period : U ^ 4 = 1 := by
  apply Subtype.ext; rw [pow_U]; ext i j; by_cases e : i = j
  · subst j; cases i <;> simp [phase, phase_pow, show (4 : I) = 0 from rfl]
  · simp [e]
private lemma orbit (j : I) : (state j).vec = (U ^ j.val).val *ᵥ (state 0).vec := by
  rw [pow_U]; ext a; cases a <;>
    simp [state, mulVec_diagonal, phase, fourierMatrix, fourierVec, phase_pow, mul_comm]
private lemma li : LinearIndependent ℂ (fun i ↦ (state i).vec) := by
  let T : Matrix A I ℂ := of fun a i ↦ state i a
  have inj : Function.Injective (fourierMatrix 4).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr
      (isUnit_iff_exists_inv.mpr ⟨fourierMatrixInv 4, fourierMatrix_mul_inv⟩)
  apply (Matrix.mulVec_injective_iff (M := T)).mp; intro v w h; apply inj; ext j
  have p := congrFun h (some j); change (∑ k, ((c j : ℂ) * fourierMatrix 4 j k) * v k) =
      ∑ k, ((c j : ℂ) * fourierMatrix 4 j k) * w k at p
  simp_rw [mul_assoc, ← Finset.mul_sum] at p
  have nz : (c j : ℂ) ≠ 0 := by
    change (↑(![1 / 5, 2 / 5, 2 / 5, 4 / 5] (j : Fin 4) : ℝ) : ℂ) ≠ 0; fin_cases j <;> norm_num
  exact mul_left_cancel₀ nz p

private lemma component (r : I) (a : A) :
    ((4 : ℂ)⁻¹ * ∑ j, (state j a) * ZMod.stdAddChar (-(j * r))) =
      a.elim 0 (fun k ↦ if k = r then (c k : ℂ) else 0) := by
  cases a with
  | none => simp [state, Ket.apply]
  | some k =>
    have e := congrFun₂ (fourierMatrix_mul_inv (n := 4)) k r
    change (∑ j, fourierMatrix 4 k j * ((4 : ℂ)⁻¹ * ZMod.stdAddChar (-(j * r)))) =
      (1 : Matrix I I ℂ) k r at e
    change (4 : ℂ)⁻¹ * (∑ j, ((c k : ℂ) * fourierMatrix 4 k j) * ZMod.stdAddChar (-(j * r))) = _
    calc _ = (c k : ℂ) * ∑ j, fourierMatrix 4 k j * ((4 : ℂ)⁻¹ * ZMod.stdAddChar (-(j * r))) := by
               simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
         _ = _ := by rw [e, Matrix.one_apply]; by_cases h : k = r <;> simp [h]

-- Never making a wrong conclusive guess costs success: the least Fourier weight is 1/25,
-- giving 4/25 rather than the square-root measurement's minimum-error success.
example : IsGreatest (successes state) (4 / 25) := by
  obtain ⟨hg, eq⟩ := optimal_cyclic state U period orbit li
  rw [eq] at hg
  have energy (r : I) : (∑ a, ‖(4 : ℂ)⁻¹ * ∑ j, (state j a) * ZMod.stdAddChar (-(j * r))‖ ^ 2) =
      ‖(c r : ℂ)‖ ^ 2 := by
    simp_rw [component]; rw [Fintype.sum_option]; simp [apply_ite]
  change IsGreatest (successes state) ((4 : ℝ) * Finset.univ.inf' Finset.univ_nonempty
    (fun r ↦ ∑ a, ‖(4 : ℂ)⁻¹ * ∑ j, (state j a) * ZMod.stdAddChar (-(j * r))‖ ^ 2)) at hg
  simp_rw [energy] at hg
  have m : Finset.univ.inf' Finset.univ_nonempty (fun r : I ↦ ‖(c r : ℂ)‖ ^ 2) = 1 / 25 := by
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : I))).trans_eq (by norm_num [c])
    · apply Finset.le_inf'; intro j _; fin_cases j <;> norm_num [c]
  rw [m] at hg; norm_num at hg ⊢; exact hg

end PhyslibExtTest.QuantumInfo.CyclicUnambiguousDiscrimination
