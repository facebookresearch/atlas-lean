/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Holding times before a walk exits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition rows, pp. 35–36. Vadhan describes hitting times and finite
transition rows. This Green matrix identity concerns transient occupation before exit rather than
stationarity or a spectral rate.
-/

@[expose] public section
namespace MathlibExt.Probability.HeldWalkExitPotentials
open Finset Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Transient kernel with local waits.** At each transient state first decide
whether to make progress. A waiting step stays at that state; a progress step uses the
original transient kernel and its associated exit mechanism. The input array may be
substochastic because an exit is not another transient visit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition rows, pp. 35–36. Vadhan uses transition rows for finite
walks. This operation inserts independent holding at state-specific rates before a possible exit.
-/
noncomputable def held (P : Matrix I I ℝ) (s : I → ℝ) : Matrix I I ℝ :=
  1-diagonal s+diagonal s*P

/-- **Holding stretches occupation columns but preserves exit labels.** Suppose a
finite transient system has a two-sided Green matrix $G$ for $1-P$. At state $j$ retain
progress probability $0<s_j\le1$ and otherwise wait. The new two-sided Green matrix
has column $j$ divided by $s_j$. Multiply the original exit rows by their local progress
rates: the resulting total mass at every exit label is unchanged. For nonnegative $G$,
the extra row-sum time is nonnegative, and is zero exactly when every positive occupation
in that starting row falls on an unslowed state. The inverse certificate is assumed;
no transience or probability conclusion for arbitrary signed matrices is claimed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and transition rows, pp. 35–36. The source defines hitting time via a
probability threshold on a finite graph. Here the time quantity is the mean number of pre-exit
visits represented by a supplied fundamental matrix, not that threshold. -/
theorem transfer {B : Type*} (P G : Matrix I I ℝ) (E : Matrix I B ℝ) (s : I → ℝ)
    (hs : ∀ i, 0 < s i ∧ s i ≤ 1) (nn : ∀ i j, 0 ≤ G i j)
    (left : (1 - P) * G = 1) (right : G * (1 - P) = 1) :
    let D := diagonal s; let H := G*diagonal (fun j ↦ (s j)⁻¹)
    (1-held P s)*H=1 ∧ H*(1-held P s)=1 ∧ H*(D*E)=G*E ∧
      ∀ i,(∑ j,H i j)-(∑ j,G i j)=∑ j,G i j*((s j)⁻¹-1) ∧
        (∑ j,G i j) ≤ (∑ j,H i j) ∧
        ((∑ j,H i j)=(∑ j,G i j) ↔ ∀ j,0 < G i j → s j=1) := by
  intro D H
  let U := diagonal (fun j ↦ (s j)⁻¹)
  have du : D*U=1 := by
    dsimp [D,U]; rw [diagonal_mul_diagonal]
    have e : (fun i ↦ s i*(s i)⁻¹)=(fun _ : I ↦ (1:ℝ)) :=
      funext fun i ↦ mul_inv_cancel₀ (hs i).1.ne'
    rw [e]; rfl
  have ud : U*D=1 := by
    dsimp [D,U]; rw [diagonal_mul_diagonal]
    have e : (fun i ↦ (s i)⁻¹*s i)=(fun _ : I ↦ (1:ℝ)) :=
      funext fun i ↦ inv_mul_cancel₀ (hs i).1.ne'
    rw [e]; rfl
  have eq : 1-held P s=D*(1-P) := by dsimp [held,D]; rw [mul_sub,mul_one]; abel
  change (1-held P s)*(G*U)=1 ∧ (G*U)*(1-held P s)=1 ∧ (G*U)*(D*E)=G*E ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [eq,Matrix.mul_assoc,← Matrix.mul_assoc (1-P),left,one_mul,du]
  · rw [eq,Matrix.mul_assoc,← Matrix.mul_assoc U,ud,one_mul,right]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc U,ud,Matrix.one_mul]
  · intro i; have hj j : H i j=G i j*(s j)⁻¹ := mul_diagonal _ _ _ _
    have one j : 1 ≤ (s j)⁻¹ := (one_le_inv₀ (hs j).1).mpr (hs j).2
    have dif : (∑ j,H i j)-(∑ j,G i j)=∑ j,G i j*((s j)⁻¹-1) := by
      simp_rw [hj,mul_sub,mul_one,sum_sub_distrib]
    have non j := mul_nonneg (nn i j) (sub_nonneg.mpr (one j))
    have total : 0 ≤ ∑ j,G i j*((s j)⁻¹-1) := sum_nonneg (fun j _ ↦ non j)
    refine ⟨dif,by linarith,⟨?_,?_⟩⟩
    · intro same j pos; rw [same,sub_self] at dif
      have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ non j)).mp dif.symm j (mem_univ _)
      exact inv_eq_one.mp (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left pos.ne'))
    · intro ok; have z j : G i j*((s j)⁻¹-1)=0 := by
        by_cases e : G i j=0; · simp [e]
        simp [ok _ (lt_of_le_of_ne (nn i j) (Ne.symm e))]
      simp_rw [z,sum_const_zero] at dif; linarith

end MathlibExt.Probability.HeldWalkExitPotentials
