/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Endpoint gain calibration from return-only second steps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, p. 36. Vadhan describes walks through transition matrices. The masked
one-step and return-only inverse is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReturnDiagonalGainCalibration
open Finset

/-- **Path table at a positive lag.**
On a finite state set, index zero is the one-step kernel; each successor inserts one
intermediate state. Entrance and exit gains are applied after composition, never at the
intermediate states.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, p. 36. Vadhan uses a stochastic transition matrix for a walk. This
positive-lag convention is used here to compare masked path tables. -/
def path {I : Type*} [Fintype I] (P : I → I → ℝ) : ℕ → I → I → ℝ
  | 0 => P
  | n+1 => fun i j ↦ ∑ k,P i k*path P n k j

private theorem constantRow {I : Type*} [Fintype I] (p : I → ℝ) (h : (∑ i, p i) = 1) n i j :
    path (fun _ ↦ p) n i j=p j := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [path,ih,←sum_mul,h,one_mul]

/-- **Masked one-step traffic plus two-step return diagonals calibrate endpoint gains.**
On a nonempty finite state set, both fits have positive transition probabilities, stochastic
rows and positive entrance and exit gains. The matrix of reciprocal-edge products of the
measured one-step table has trivial kernel. Then only reciprocal global rescaling of the gains
is invisible; the whole stochastic kernel is fixed. With constant rows, two different positive
laws can instead generate identical masked tables at every positive lag, even if all
destinations and not just returns are recorded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, p. 36. Vadhan evolves a distribution with its transition matrix. The
two-gain return-diagonal calibration and all-lag obstruction are derived here. -/
theorem identify {I : Type*} [Fintype I] [Nonempty I] (P Q : I → I → ℝ) (a b A B : I → ℝ)
    (pos : ∀ i j, 0 < P i j) (rows : ∀ i, (∑ j, P i j) = 1 ∧ (∑ j, Q i j) = 1)
    (gain : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < A i ∧ 0 < B i) :
    let M := fun i j ↦ a i*P i j*b j
    let inj := ∀ z : I → ℝ,(∀ i,(∑ j,M i j*M j i*z j)=0) → ∀ i,z i=0
    (inj → (((∀ i j,M i j=A i*Q i j*B j) ∧
      (∀ i,a i*path P 1 i i*b i=A i*path Q 1 i i*B i)) ↔
      P=Q ∧ ∃ k>0,∀ i,A i=k*a i ∧ k*B i=b i)) ∧
      (let p := fun x : Bool ↦ if x then (1/4:ℝ) else 3/4
       let q := fun x : Bool ↦ if x then (2/3:ℝ) else 1/3
       p≠q ∧ ∀ n i j,path (fun _ ↦ p) n i j/p j=path (fun _ ↦ q) n i j/q j) := by
  classical
  intro M inj; constructor
  · intro invert; constructor
    · rintro ⟨one,two⟩
      let f := fun i ↦ 1/(a i*b i); let g := fun i ↦ 1/(A i*B i)
      have first i j : M i j*M j i*f j=a i*(P i j*P j i)*b i := by
        dsimp [M,f]; field_simp [(gain j).1.ne',(gain j).2.1.ne']
      have second i j : M i j*M j i*g j=A i*(Q i j*Q j i)*B i := by
        rw [one,one]; dsimp [g]; field_simp [(gain j).2.2.1.ne',(gain j).2.2.2.ne']
      have z := invert (fun j ↦ f j-g j) (by
        intro i
        simp only [mul_sub,sum_sub_distrib,first,second,←sum_mul,←mul_sum]
        exact sub_eq_zero.mpr (two i))
      have products i : a i*b i=A i*B i := by
        have v := sub_eq_zero.mp (z i)
        simpa only [f,g,one_div,inv_inj] using v
      let h := fun i ↦ b i/B i
      have ratio i : A i=a i*h i := by
        dsimp [h]
        field_simp [(gain i).2.2.2.ne']
        linear_combination -(products i)
      have edge i j : P i j*h j=h i*Q i j := by
        have e := one i j; change a i*P i j*b j=A i*Q i j*B j at e; rw [ratio] at e
        apply mul_left_cancel₀ (gain i).1.ne'; dsimp only [h] at e ⊢
        field_simp [(gain j).2.2.2.ne',(gain i).2.2.2.ne'] at e ⊢; linear_combination e
      obtain ⟨o,_,maximum⟩ := univ.exists_max_image h univ_nonempty
      have flat i : h i=h o := by
        have sum0 : (∑ j,P o j*(h o-h j))=0 := by
          simp only [mul_sub,sum_sub_distrib,←sum_mul,edge,←mul_sum,(rows o).1,(rows o).2]; ring
        have e := single_le_sum (s:=univ) (fun j _ ↦ mul_nonneg (pos o j).le
          (sub_nonneg.mpr (maximum j (mem_univ j)))) (mem_univ i)
        rw [sum0] at e; exact le_antisymm (maximum i (mem_univ i)) (by
          by_contra! lt; exact (mul_pos (pos o i) (sub_pos.mpr lt)).not_ge e)
      have hp : 0<h o := div_pos (gain o).2.1 (gain o).2.2.2
      refine ⟨?_,h o,hp,?_⟩
      · funext i j; have e := edge i j; rw [flat j,flat i,mul_comm (P i j)] at e
        exact mul_left_cancel₀ hp.ne' e
      · intro i
        rw [←flat i]
        exact ⟨(ratio i).trans (mul_comm ..),div_mul_cancel₀ _ (gain i).2.2.2.ne'⟩
    · rintro ⟨rfl,k,_,scale⟩; constructor
      · intro i j; dsimp only [M]; rw [(scale i).1,←(scale j).2]; ring
      · intro i; rw [(scale i).1,←(scale i).2]; ring
  · intro p q; refine ⟨fun e ↦ ?_,?_⟩
    · have t := congrFun e true; norm_num [p,q] at t
    · intro n i j
      rw [constantRow p (by norm_num [p,Fintype.sum_bool]),
        constantRow q (by norm_num [q,Fintype.sum_bool])]
      cases j <;> norm_num [p,q]

end MathlibExt.Probability.ReturnDiagonalGainCalibration
