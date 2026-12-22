/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Unmarked extra steps in successive endpoint measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37; §4.3, squaring walks, pp. 105–106. Vadhan composes
finite walk transitions. The unmarked extra-step model, half threshold and inverse are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.JitteredSuccessiveWalkReads
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Readout when the clock occasionally advances one extra tick.** At nominal
time zero return the starting site unless the extra transition occurs. At nominal time
one compose this same mixed clock with an ordinary transition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37; §4.3, squaring walks, pp. 105–106. Vadhan gives
the finite transition table and its square. The unmarked extra-tick readout is defined here. -/
def clock (P : Matrix I I ℝ) (t : ℝ) := (1-t) • (1 : Matrix I I ℝ)+t • P

/-- **Consecutive clock readings identify a nontrivial finite walk below half jitter.**
Take a finite nonnegative transition table with each row summing to one. If the common
extra-step probability lies from zero up to but not including one half, its zero-horizon
table is injective on real signals. A second endpoint table at nominal horizon one then
fixes the walk and any entry differing from the identity fixes the extra-step probability.
Without the strict upper bound distinct two-site models can agree at both horizons.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37; §4.3, squaring walks, pp. 105–106. Vadhan uses
matrix multiplication for a two-step walk. The two-horizon calibration and the boundary example
are proved here. -/
theorem identify (P : Matrix I I ℝ) (t : ℝ) (lo : 0 ≤ t) (hi : t < 1 / 2)
    (nn : ∀ i j, 0 ≤ P i j) (norm : ∀ i, (∑ j, P i j) = 1) :
    let A := clock P t; let B := A*P
    Function.Injective A.mulVec ∧
      (∀ Q s,clock Q s=A → clock Q s*Q=B → Q=P ∧ (t=s ∨ P=1)) ∧
      (let X : Matrix Bool Bool ℝ := fun i j ↦ if i=j then 0 else 1
       let Y : Matrix Bool Bool ℝ := fun i j ↦ if i=j then 1/3 else 2/3
       X≠Y ∧ clock X (1/2)=clock Y (3/4) ∧ clock X (1/2)*X=clock Y (3/4)*Y) := by
  classical
  intro A B
  have ker (v : I → ℝ) (h : A *ᵥ v=0) : v=0 := by
    by_contra ne
    have nz : ∃ k,v k≠0 := by_contra fun no ↦ ne (funext fun i ↦ by simpa using not_exists.mp no i)
    obtain ⟨k,hk⟩ := nz
    obtain ⟨i,_,maximal⟩ := exists_max_image univ (fun j ↦ |v j|) ⟨k,mem_univ _⟩
    have pos : 0 < |v i| := (abs_pos.mpr hk).trans_le (maximal k (mem_univ _))
    have bound : |(P *ᵥ v) i| ≤ |v i| := by
      dsimp only [mulVec,dotProduct]; apply (abs_sum_le_sum_abs _ _).trans
      calc (∑ j,|P i j*v j|) ≤ ∑ j,P i j*|v i| := by
             apply sum_le_sum; intro j _; rw [abs_mul,abs_of_nonneg (nn i j)]
             exact mul_le_mul_of_nonneg_left (maximal j (mem_univ j)) (nn i j)
           _ = _ := by rw [← sum_mul,norm,one_mul]
    dsimp only [A,clock] at h; rw [add_mulVec,smul_mulVec,one_mulVec,smul_mulVec] at h
    have z := congrFun h i; change (1-t)*v i+t*(P *ᵥ v) i=0 at z
    have eq := congrArg abs (show (1-t)*v i= -(t*(P *ᵥ v) i) by linarith only [z])
    rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg lo,abs_of_nonneg (by linarith : 0 ≤ 1-t)] at eq
    nlinarith only [eq,mul_le_mul_of_nonneg_left bound lo,mul_pos (by linarith : 0 < 1-2*t) pos]
  have inj : Function.Injective A.mulVec := by
    intro v w eq; apply sub_eq_zero.mp; apply ker; rw [mulVec_sub,eq,sub_self]
  refine ⟨inj,?_,?_⟩
  · intro Q s h fit; rw [h] at fit; have qp : Q=P := by
      ext i j; exact congrFun (inj (funext fun a ↦ congrFun (congrFun fit a) j)) i
    subst Q; refine ⟨rfl,?_⟩; by_cases eq : t=s; · exact Or.inl eq
    right; ext i j; have e := congrFun (congrFun h i) j
    change (1-s)*(1 : Matrix I I ℝ) i j+s*P i j=(1-t)*(1 : Matrix I I ℝ) i j+t*P i j at e
    apply mul_left_cancel₀ (sub_ne_zero.mpr eq); linear_combination -e
  · intro X Y; refine ⟨fun eq ↦ ?_,?_,?_⟩
    · have z := congrFun (congrFun eq false) false; norm_num [X,Y] at z
    · ext i j; simp only [clock,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      cases i <;> cases j <;> norm_num [X,Y]
    · ext i j; rw [Matrix.mul_apply,Matrix.mul_apply]; simp only [Fintype.sum_bool,clock,
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
      cases i <;> cases j <;> norm_num [X,Y]

end MathlibExt.Probability.JitteredSuccessiveWalkReads
