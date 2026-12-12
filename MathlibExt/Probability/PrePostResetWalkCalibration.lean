/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Calibrating a walk with pre-step and post-step resets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan represents finite walks by their
transitions. The pre/post reset comparison, unique calibration and stationary ambiguity are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.PrePostResetWalkCalibration
open Finset
variable {I : Type*} [Fintype I]

/-- **A reset after a single ordinary transition.** From each starting site use the
ordinary endpoint with probability $1-r$ and the specified fresh law with probability $r$.
The law does not depend on the starting point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan represents finite walks by transition
probabilities. The controlled post-step reset is defined here. -/
def afterStep (q : I → ℝ) (K : I → I → ℝ) (r : ℝ) (i j : I) := (1-r)*K i j+r*q j

/-- **A reset before a single ordinary transition.** When the reset triggers, draw a
fresh start from the supplied law and take an ordinary step from it. The nonreset term
is exactly the same as in the post-step protocol.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan composes finite transitions. This
before-step version of the reset experiment is defined here. -/
noncomputable def beforeStep (q : I → ℝ) (K : I → I → ℝ) (r : ℝ) (i j : I) :=
  (1-r)*K i j+r*∑ a,q a*K a j

/-- **Moving a reset identifies its rate exactly when its starting law drifts.**
Take a known normalized nonnegative reset law, a normalized observed post-step table and
a second table of pre-step observations. At each proposed reset rate from zero inclusive
to one exclusive, there is at most one compatible transition kernel: remove the reset
component and renormalize each row. Nonnegativity and a row-independent proportionality
to the observed drift are necessary and sufficient. Nonzero drift fixes the rate; with
zero drift the two tables must coincide and only the entrywise nonnegativity limits remain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan describes the action of a finite walk on a
distribution. These calibration and feasibility statements for moving a reset are proved here. -/
theorem calibrate (q : I → ℝ) (A B : I → I → ℝ) (qn : ∑ i, q i = 1) (row : ∀ i, ∑ j, A i j = 1) :
    let drift := fun j ↦ (∑ i,q i*A i j)-q j
    let undo := fun r i j ↦ (A i j-r*q j)/(1-r)
    let fit := fun r K ↦ (∀ i j,0 ≤ K i j) ∧ (∀ i,∑ j,K i j=1) ∧
      (∀ i j,afterStep q K r i j=A i j) ∧ ∀ i j,beforeStep q K r i j=B i j
    let ok := fun r ↦ (∀ i j,r*q j ≤ A i j) ∧ ∀ i j,(1-r)*(B i j-A i j)=r*drift j
    (∀ r : ℝ,0 ≤ r → r < 1 → ∀ K,fit r K ↔ K=undo r ∧ ok r) ∧
      (∀ r s : ℝ,ok r → ok s → (∃ j,drift j≠0) → r=s) ∧
      ((∀ j,drift j=0) → ∀ r : ℝ,r < 1 → (ok r ↔ B=A ∧ ∀ i j,r*q j ≤ A i j)) := by
  intro drift undo fit ok
  have recover r (pr : r < 1) i j : (1-r)*undo r i j=A i j-r*q j := by
    dsimp only [undo]; field_simp [(sub_pos.mpr pr).ne']
  have pre r (pr : r < 1) i j : (1-r)*(beforeStep q (undo r) r i j-A i j)=r*drift j := by
    have sum : (1-r)*(∑ a,q a*undo r a j)=(∑ a,q a*A a j)-r*q j := by
      calc _ = ∑ a,q a*((1-r)*undo r a j) := by rw [mul_sum]; apply sum_congr rfl; intro a _; ring
           _ = _ := by simp_rw [recover r pr,mul_sub]; rw [sum_sub_distrib,← sum_mul,qn,one_mul]
    dsimp only [beforeStep,drift]; linear_combination (1-r)*(recover r pr i j)+r*sum
  refine ⟨?_,?_,?_⟩
  · intro r _ pr K; constructor
    · rintro ⟨pos,_,h,b⟩; have eq : K=undo r := by
        funext i j; apply mul_left_cancel₀ (sub_pos.mpr pr).ne'; rw [recover r pr]
        have v := h i j; dsimp only [afterStep] at v; linarith only [v]
      subst K; refine ⟨rfl,fun i j ↦ ?_,fun i j ↦ b i j ▸ pre r pr i j⟩
      exact sub_nonneg.mp ((recover r pr i j) ▸ mul_nonneg (sub_pos.mpr pr).le (pos i j))
    · rintro ⟨rfl,cap,h⟩
      refine ⟨fun i j ↦ div_nonneg (sub_nonneg.mpr (cap i j)) (sub_pos.mpr pr).le,?_,?_,?_⟩
      · intro i; dsimp only [undo]; rw [← sum_div,sum_sub_distrib,← mul_sum,row,qn,mul_one]
        exact div_self (sub_pos.mpr pr).ne'
      · intro i j; dsimp only [afterStep]; rw [recover r pr]; ring
      · intro i j; apply mul_left_cancel₀ (sub_pos.mpr pr).ne'
        linear_combination pre r pr i j-h i j
  · intro r s u v h; obtain ⟨j,nz⟩ := h; apply mul_right_cancel₀ nz
    linear_combination (1-r)*v.2 j j-(1-s)*u.2 j j
  · intro zero r pr; constructor
    · rintro ⟨cap,h⟩; refine ⟨?_,cap⟩; funext i j; have z := h i j; rw [zero,mul_zero] at z
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (sub_pos.mpr pr).ne')
    · rintro ⟨rfl,cap⟩; exact ⟨cap,fun i j ↦ by simp [zero]⟩

end MathlibExt.Probability.PrePostResetWalkCalibration
