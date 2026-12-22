/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Laziness calibration of a local–outer–local step

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, zig–zag walk steps, pp. 110–111. Vadhan builds walks with local steps on both sides of an
outer port rotation. The three-setting recovery and explicit singular two-setting ambiguity are
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CloudLazinessSandwichProbes
open Matrix

/-- **Outer port step surrounded by two equally lazy local steps.** At intensity $t$
the local transition is $I+t(K-I)$, independently before and after the outer transition.
Observation is of the full endpoint matrix, not merely the outer vertex label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, zig–zag walk steps, pp. 110–111. Vadhan interposes a rotation between local walk steps.
This lazy version of the sandwich is defined here. -/
def probe {I : Type*} [Fintype I] [DecidableEq I] (K P : Matrix I I ℝ) (t : ℝ) :=
  let L := 1+t • (K-1); L*P*L

/-- **Three intensities recover the outer matrix; two singular settings can hide a port swap.**
The outer matrices may be arbitrary real matrices on a finite port space. Any three
different intensities identify them using the same local kernel. The two-setting
obstruction uses a four-port symmetric stochastic mixer and permutation matrices of
two distinct involutions, with intensities one half and two thirds, both interior.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3, zig–zag walk steps, pp. 110–111. Vadhan defines a local–outer–local walk. Polynomial
identification and the two-setting counterexample for tunable local steps are proved here. -/
theorem recovery {I : Type*} [Fintype I] [DecidableEq I] (K P Q : Matrix I I ℝ) (a b c : ℝ)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ((probe K P a=probe K Q a ∧ probe K P b=probe K Q b ∧ probe K P c=probe K Q c) ↔ P=Q) ∧
      ∃ (L : Matrix (Fin 4) (Fin 4) ℝ) (s t : Equiv.Perm (Fin 4)),
        (∀ i j,0≤L i j ∧ L i j=L j i) ∧ (∀ i,(∑ j,L i j)=1) ∧
        Function.Involutive s ∧ Function.Involutive t ∧ s≠t ∧
        let M := fun (e : Equiv.Perm (Fin 4)) i j ↦ if e i=j then (1:ℝ) else 0
        probe L (M s) (1/2)=probe L (M t) (1/2) ∧ probe L (M s) (2/3)=probe L (M t) (2/3) := by
  let H := K-1
  have expand (A : Matrix I I ℝ) (t : ℝ) :
      probe K A t=A+t • (H*A+A*H)+(t*t) • (H*A*H) := by
    dsimp only [probe,H]; simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,
      Matrix.mul_smul,smul_add,smul_smul]; abel
  have poly (u v w : ℝ) (h : ∀ x ∈ [a,b,c],u+x*v+x*x*w=0) : u=0 := by
    have A := h a (by simp); have B := h b (by simp); have C := h c (by simp)
    have sec (x y : ℝ) (ne : x≠y) (X : u+x*v+x*x*w=0) (Y : u+y*v+y*y*w=0) : v+(x+y)*w=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr ne); linear_combination X-Y
    have l := sec a b ab A B; have r := sec a c ac A C
    have z : w=0 := by apply mul_left_cancel₀ (sub_ne_zero.mpr bc); linear_combination l-r
    rw [z,mul_zero,add_zero] at l; simpa only [z,l,mul_zero,add_zero] using A
  constructor
  · constructor
    · rintro ⟨A,B,C⟩; ext i j; apply sub_eq_zero.mp
      apply poly (P i j-Q i j) ((H*P+P*H) i j-(H*Q+Q*H) i j) ((H*P*H) i j-(H*Q*H) i j)
      intro x hx; have e : probe K P x=probe K Q x := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      rw [expand,expand] at e; have eq := congrFun (congrFun e i) j
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at eq ⊢; linear_combination eq
    · rintro rfl; exact ⟨rfl,rfl,rfl⟩
  · let L : Matrix (Fin 4) (Fin 4) ℝ := !![0,3/4,0,1/4;3/4,0,1/4,0;0,1/4,0,3/4;1/4,0,3/4,0]
    let s := Equiv.swap (0 : Fin 4) 1; let t := Equiv.swap (2 : Fin 4) 3
    refine ⟨L,s,t,?_,?_,Equiv.swap_apply_self _ _,Equiv.swap_apply_self _ _,?_,?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [L,Matrix.of_apply]
    · intro i; fin_cases i <;> norm_num [L,Fin.sum_univ_four,Matrix.of_apply]
    · intro h; have e := DFunLike.congr_fun h 0; norm_num [s,t,Equiv.swap_apply_def] at e
    · let localStep := fun x : ℝ ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ)+x • (L-1)
      have entry (P : Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ) (i j : Fin 4) : probe L P x i j=
          ∑ k,(∑ h,localStep x i h*P h k)*localStep x k j := by
        change ((localStep x*P)*localStep x) i j=_
        rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro k _; rw [Matrix.mul_apply]
      intro M; constructor <;> apply Matrix.ext <;> intro i j
      · exact (entry (M s) (1/2) i j).trans ((by
          fin_cases i <;> fin_cases j <;> norm_num [M,localStep,L,s,t,Fin.sum_univ_four,
            Matrix.one_apply,Matrix.of_apply,Equiv.swap_apply_def,
            Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
          : (∑ k,(∑ h,localStep (1/2) i h*M s h k)*localStep (1/2) k j)=
              ∑ k,(∑ h,localStep (1/2) i h*M t h k)*localStep (1/2) k j).trans
          (entry (M t) (1/2) i j).symm)
      · exact (entry (M s) (2/3) i j).trans ((by
          fin_cases i <;> fin_cases j <;> norm_num [M,localStep,L,s,t,Fin.sum_univ_four,
            Matrix.one_apply,Matrix.of_apply,Equiv.swap_apply_def,
            Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
          : (∑ k,(∑ h,localStep (2/3) i h*M s h k)*localStep (2/3) k j)=
              ∑ k,(∑ h,localStep (2/3) i h*M t h k)*localStep (2/3) k j).trans
          (entry (M t) (2/3) i j).symm)

end MathlibExt.Probability.CloudLazinessSandwichProbes
