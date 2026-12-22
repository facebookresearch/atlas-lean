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
# Reversal detection from endpoint collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and powers, pp. 35–37; §4.2, walk observations, pp. 92–93. Vadhan
models walks by transition matrices. The endpoint collision experiment and its adjacent-lag
rigidity and counterexample are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AdjacentLagReversalRigidity
open Finset Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Weighted endpoint collision score.** Two arms drawn independently from
the indicated transition tables share a starting vertex sampled with weights $w$. The
score is the probability their terminal vertices coincide when these inputs are laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and powers, pp. 35–37; §4.2, walk observations, pp. 92–93. Vadhan
models finite walks by transition matrices. This coupled-start endpoint test is defined here. -/
def collision (w : I → ℝ) (A B : Matrix I I ℝ) := ∑ i,∑ j,w i*(A i j*B i j)

/-- **Two adjacent collision gaps detect reversibility of an invertible walk.**
Compare two forward arms, two backward arms and one of each at a common lag. For strictly
positive center weights, the sum of the two same-direction scores minus twice the mixed
score vanishes exactly when the endpoint kernels agree. With an invertible forward table,
two successive zero gaps certify equality of the one-step tables. The second table may
be the stationary reverse. Without invertibility a strictly positive doubly stochastic
three-state example differs from its transpose yet agrees at every lag of at least two.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transitions and powers, pp. 35–37; §4.2, walk observations, pp. 92–93. Vadhan
treats walk observations and transition powers. The collision gap criterion and singular masking
example are proved here. -/
theorem detect (w : I → ℝ) (pos : ∀ i, 0 < w i) (P Q : Matrix I I ℝ) (k : ℕ) :
    let gap := fun n : ℕ ↦ collision w (P^n) (P^n)+collision w (Q^n) (Q^n)-2*collision w (P^n) (Q^n)
    (∀ n,gap n=∑ i,∑ j,w i*((P^n) i j-(Q^n) i j)^2) ∧
      (IsUnit P → (gap k=0 ∧ gap (k+1)=0 ↔ P=Q)) ∧
      ∃ T : Matrix (Fin 3) (Fin 3) ℝ,(∀ i j,0 < T i j) ∧ (∀ i,(∑ j,T i j)=1) ∧
        (∀ j,(∑ i,T i j)=1) ∧ T≠Tᵀ ∧ ∀ n : ℕ,2 ≤ n → T^n=Tᵀ^n := by
  classical
  intro gap
  have en n : gap n=∑ i,∑ j,w i*((P^n) i j-(Q^n) i j)^2 := by
    dsimp only [gap,collision]; simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
  have zero n : gap n=0 ↔ P^n=Q^n := by
    rw [en]; constructor
    · intro eq; ext i j
      have nn i j := mul_nonneg (pos i).le (sq_nonneg ((P^n) i j-(Q^n) i j))
      have row := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ nn i j))).mp eq
      have atj := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn i j)).mp
        (row i (mem_univ i)) j (mem_univ j)
      have z := (mul_eq_zero.mp atj).resolve_left (pos i).ne'
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp z)
    · intro eq; simp [eq]
  refine ⟨en,?_,?_⟩
  · intro inv; rw [zero,zero]; constructor
    · rintro ⟨a,b⟩; rw [pow_succ,pow_succ,← a] at b; exact (inv.pow k).mul_left_cancel b
    · rintro rfl; exact ⟨rfl,rfl⟩
  · let T : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦
      1/3+(if i=0 then 1 else if i=1 then -1 else 0)*(if j=2 then -2 else 1)/12
    let U : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 1/3
    have square : T^2=U := by
      ext i j; rw [pow_two,Matrix.mul_apply]
      fin_cases i <;> fin_cases j <;> norm_num [T,U,Fin.sum_univ_three]
    have prod : U*T=U := by
      ext i j; rw [Matrix.mul_apply]
      fin_cases j <;> norm_num [U,T,Fin.sum_univ_three]
    have power m : T^(m+2)=U := by
      induction m with
      | zero => exact square
      | succ m ih => rw [show m+1+2=m+2+1 by omega,pow_succ,ih,prod]
    refine ⟨T,?_,?_,?_,?_,?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [T]
    · intro i; fin_cases i <;> norm_num [T,Fin.sum_univ_three]
    · intro j; fin_cases j <;> norm_num [T,Fin.sum_univ_three]
    · intro eq; have e := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) eq
      change T 0 1=T 1 0 at e; norm_num [T] at e
    · intro n hn; obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩; rw [← transpose_pow,power]; rfl

end MathlibExt.Probability.AdjacentLagReversalRigidity
