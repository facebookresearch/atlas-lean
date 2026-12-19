/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identification from geometric walk observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36. Vadhan evolves walks at fixed times. This statement
conditions on a supplied endpoint kernel satisfying a geometric first-step law, not on
invertibility of the original chain.
-/

@[expose] public section
namespace MathlibExt.Probability.GeometricClockKernelIdentification
variable {I : Type*} [DecidableEq I] [Fintype I]

/-- **First-step equation at a geometric clock.** With probability $a$ observe the
current state immediately. Otherwise take one transition and start the same clock again.
The endpoint matrix maps the initial state to the observation; the time itself is not
included in the observation. This is a condition on a supplied matrix, not an existence claim.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36. Vadhan describes finite matrix walk steps. The
independent geometric stopping clock is an additional observation rule. -/
def firstStep (a : ℝ) (P R : Matrix I I ℝ) := R=a • (1 : Matrix I I ℝ)+(1-a) • (P*R)

private theorem inverse_eq (a : ℝ) (pos : a ≠ 0) (P R : Matrix I I ℝ) (h : firstStep a P R) :
    IsUnit R ∧ a • R⁻¹=1-(1-a) • P := by
  let T : Matrix I I ℝ := 1-(1-a) • P
  have eq : T*R=a • (1 : Matrix I I ℝ) := by
    dsimp [T]; rw [sub_mul,one_mul,Matrix.smul_mul]; exact sub_eq_of_eq_add h
  have left : (a⁻¹ • T)*R=1 := by rw [Matrix.smul_mul,eq,smul_smul,inv_mul_cancel₀ pos,one_smul]
  have inv := Matrix.inv_eq_left_inv left
  exact ⟨IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp left),by rw [inv,smul_smul,mul_inv_cancel₀ pos,
    one_smul]⟩

/-- **Identification and comparison of two observation clocks.** On a finite state set,
a supplied geometric endpoint table at known stopping probability strictly between zero
and one is invertible and determines the one-step table uniquely. At any second positive
stopping probability the scaled inverse endpoint tables satisfy the displayed comparison.
No inverse of the original walk is taken. Nonnegative stochastic rows and clock rates at
most one are needed to interpret the algebra as probabilities; in particular stopping
immediately always gives the identity endpoint table, independent of the walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions, pp. 35–36. Vadhan gives the ordinary matrix transition rule.
These finite-dimensional inverse identities are derived for the supplied geometric observation
equations, not for an arbitrary measured table. -/
theorem identify (a : ℝ) (lo : 0 < a) (hi : a < 1) (P R : Matrix I I ℝ) (h : firstStep a P R) :
    IsUnit R ∧ P=(1-a)⁻¹ • (1-a • R⁻¹) ∧ (∀ Q,firstStep a Q R → Q=P) ∧
      ∀ b : ℝ,0<b → ∀ S,firstStep b P S → (1-b) • (1-a • R⁻¹)=(1-a) • (1-b • S⁻¹) := by
  have rule (Q : Matrix I I ℝ) (ok : firstStep a Q R) : 1-a • R⁻¹=(1-a) • Q := by
    rw [(inverse_eq a lo.ne' Q R ok).2]; abel
  have nz := (sub_pos.mpr hi).ne'
  have recover (Q : Matrix I I ℝ) (ok : firstStep a Q R) : (1-a)⁻¹ • (1-a • R⁻¹)=Q := by
    rw [rule Q ok,smul_smul,inv_mul_cancel₀ nz,one_smul]
  refine ⟨(inverse_eq a lo.ne' P R h).1,(recover P h).symm,
    fun Q v ↦ (recover Q v).symm.trans (recover P h),?_⟩
  intro b pos S ok; rw [rule P h,(inverse_eq b pos.ne' P S ok).2]
  simp only [sub_sub_cancel,smul_smul,mul_comm (1-b) (1-a)]

end MathlibExt.Probability.GeometricClockKernelIdentification
