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

/-- **First-step equation at a geometric clock.** For a real number $a$ and real square matrices
$P$ and $R$ indexed by a finite type, `firstStep a P R` is the equation $R = aI + (1-a)PR$. It
is a condition on the supplied matrix $R$, not an existence claim. When $0 \le a \le 1$ and $P$
has nonnegative rows summing to one, it is the first-step law of the endpoint matrix of a walk
that, at each tick, stops and is observed with probability $a$ and otherwise takes one
transition of $P$ and starts the same clock again.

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

/-- **Identification and comparison of two observation clocks.** Let $P$ and $R$ be real square
matrices indexed by a finite type and let $0 < a < 1$ with $R = aI + (1-a)PR$. Then $R$ is
invertible and $P = (1-a)^{-1}(I - aR^{-1})$; in particular every matrix $Q$ with
$R = aI + (1-a)QR$ equals $P$. Moreover, for every real $b > 0$ and every real matrix $S$ with
$S = bI + (1-b)PS$ (the same $P$),
$$(1-b)(I - aR^{-1}) = (1-a)(I - bS^{-1}).$$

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
