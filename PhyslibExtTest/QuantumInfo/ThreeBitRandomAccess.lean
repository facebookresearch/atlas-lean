/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ThreeBitRandomAccess
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open QubitRandomAccess Matrix Complex PauliMatrix
open scoped Matrix

namespace ThreeBitRandomAccessExamples

private abbrev Q := Fin 2
private abbrev X := Fin 3 → Bool

private def bits : (Bool × Bool × Bool) ≃ X where
  toFun t := ![t.1, t.2.1, t.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv _ := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

private def zState (b : Bool) : MState Q := MState.pure (Ket.basis (if b then 1 else 0 : Q))

private lemma read_z (b s : Bool) :
    ((pauliDecoder 2).measure (zState b) s : ℝ) = if b = s then 1 else 0 := by
  change inner ℝ ((pauliDecoder 2).mats s) (zState b).M = _
  rw [HermitianMat.inner_eq_re_trace]
  change (((1/2 : ℝ) • ((1 : Matrix Q Q ℂ) + (if s then -1 else 1 : ℝ) •
    pauliMatrix (.inr 2))) * (zState b).m).trace.re = _
  cases b <;> cases s <;> norm_num [zState, pauliMatrix, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, MState.pure_apply, Ket.basis, Ket.apply, Matrix.one_apply,
    Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

-- An ordinary majority-bit encoding read in the Z basis gets exactly 18 of 24 requests right.
private def major (x : X) := (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 0)

example : meanSuccess (fun x ↦ zState (major x)) (fun _ ↦ pauliDecoder 2) = 3/4 := by
  unfold meanSuccess
  simp_rw [read_z]
  rw [← bits.sum_comp]
  have hc (t : Bool × Bool × Bool) : bits t = ![t.1,t.2.1,t.2.2] := rfl
  simp only [Fin.sum_univ_three]; norm_num [hc, major, Fintype.sum_prod_type]

-- A nonprojective biased decoder ignores its input and returns zero three quarters of the time.
-- Its mean is one half for every encoding, even though its two effects have unequal traces.
private def coin : POVM Bool Q where
  mats b := (if b then (1/4 : ℝ) else 3/4) • 1
  nonneg b := smul_nonneg (by cases b <;> norm_num) zero_le_one
  normalized := by rw [Fintype.sum_bool]; change (1/4 : ℝ) • _ + (3/4 : ℝ) • _ = _; module

example (E : X → MState Q) : meanSuccess E (fun _ ↦ coin) = 1/2 := by
  have h (ρ : MState Q) (b : Bool) : (coin.measure ρ b : ℝ) = if b then 1/4 else 3/4 := by
    change inner ℝ ((if b then (1/4 : ℝ) else 3/4) • (1 : HermitianMat Q ℂ)) ρ.M = _
    rw [HermitianMat.inner_smul_left, HermitianMat.one_inner, ρ.tr, mul_one]
  unfold meanSuccess; simp_rw [h]; rw [← bits.sum_comp]
  have hc (t : Bool × Bool × Bool) : bits t = ![t.1,t.2.1,t.2.2] := rfl
  simp only [Fin.sum_univ_three]; norm_num [hc, Fintype.sum_prod_type]

-- All three bits of 011 attain the optimum, with the positive imaginary off-diagonal
-- expected from a negative Y component. This distinguishes Y from its complex conjugate.
example :
    let x : X := ![false, true, true]
    (cubeEncoding x).m 0 1 = ((1 : ℂ)+I)/(2 * (Real.sqrt 3 : ℝ)) ∧
    ∀ j, ((pauliDecoder j).measure (cubeEncoding x) (x j) : ℝ) = (1 + 1 / Real.sqrt 3)/2 := by
  intro x
  refine ⟨?_, optimal_three_to_one.2.2 x⟩
  change (((1 / Real.sqrt 3 : ℝ) : ℂ) - I * ((-1 / Real.sqrt 3 : ℝ) : ℂ))/2 = _
  push_cast; ring

end ThreeBitRandomAccessExamples
