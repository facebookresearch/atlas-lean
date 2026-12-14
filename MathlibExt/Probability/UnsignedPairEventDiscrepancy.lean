/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unsigned discrepancies on two-label tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference measured by events, p. 169. Vadhan defines statistical difference
using event probabilities. The inverse with observations restricted to pairs and the exceptional
size are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnsignedPairEventDiscrepancy
open Finset

/-- **Unsigned discrepancy observed on a two-label test.** For distinct labels
its event accepts exactly those two symbols. The signed masses are the differences between
the two source laws and sum to zero; the audit loses the orientation of the difference.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference measured by events, p. 169. Vadhan uses tests of event masses to
define statistical difference. The pair-restricted unsigned measurement is defined here. -/
def gap {I : Type*} (x : I → ℝ) (i j : I) := |x i+x j|

/-- **Two-label unsigned gaps recover a discrepancy vector up to global sign.**
On a finite alphabet of at least five labels, suppose both candidate signed mass vectors
sum to zero. Squared pair observations determine all diagonal squares and all two-coordinate
products, hence determine every coordinate up to one simultaneous sign choice. Two different
four-label discrepancies have identical pair tests although neither is the negative of the
other. Each of the example vectors can be realized by perturbing the uniform law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference measured by events, p. 169. Vadhan defines statistical distance by
maximizing over all events. The two-label reconstruction, sign ambiguity and four-label example
are proved here. -/
theorem recover {I : Type*} [Fintype I] [DecidableEq I] (size : 5 ≤ Fintype.card I)
    (x y : I → ℝ) (zx : (∑ i, x i) = 0) (zy : (∑ i, y i) = 0) :
    let n : ℝ := Fintype.card I; let energy := fun (z : I → ℝ) ↦ ∑ i,z i^2
    let row := fun z i ↦ ∑ j ∈ univ.erase i,(gap z i j)^2
    (∀ i,row x i=(n-4)*x i^2+energy x) ∧
      ((∀ i j,i≠j → gap x i j=gap y i j) ↔ x=y ∨ ∀ i,x i= -y i) ∧
      ∃ a b : Fin 4 → ℝ,(∑ i,a i)=0 ∧ (∑ i,b i)=0 ∧ a≠b ∧ (∃ i,a i≠ -b i) ∧
        (∀ i,0 ≤ 1/4+a i ∧ 0 ≤ 1/4+b i) ∧ ∀ i j,i≠j → gap a i j=gap b i j := by
  classical
  intro n energy row
  have form (z : I → ℝ) (zero : (∑ i,z i)=0) i : row z i=(n-4)*z i^2+energy z := by
    have exp j : (gap z i j)^2=z i^2+2*z i*z j+z j^2 := by dsimp [gap]; rw [sq_abs]; ring
    have s := sum_erase_add univ (fun j ↦ (gap z i j)^2) (mem_univ i)
    have full : (∑ j,(gap z i j)^2)=n*z i^2+energy z := by
      simp only [exp,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,zero,mul_zero,
        add_zero,n,energy]
    rw [full,exp] at s; dsimp only [row]; linear_combination s
  refine ⟨form x zx,⟨?_,?_⟩,?_⟩
  · intro obs
    have eq i : row x i=row y i :=
      sum_congr rfl (fun j hj ↦ by rw [obs i j (mem_erase.mp hj).1.symm])
    have rows i := (form x zx i).symm.trans ((eq i).trans (form y zy i))
    have sum := congrArg (fun z : I → ℝ ↦ ∑ i,z i) (funext rows)
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at sum
    change (n-4)*energy x+n*energy x=(n-4)*energy y+n*energy y at sum
    have big : (5:ℝ) ≤ n := by dsimp [n]; exact_mod_cast size
    have en : energy x=energy y := by
      apply mul_left_cancel₀ (show 2*n-4 ≠ 0 by linarith); linear_combination sum
    have squares i : x i^2=y i^2 := by have h := rows i; rw [en,add_left_inj] at h
                                       exact mul_left_cancel₀ (by linarith : n-4≠0) h
    have prod i j : x i*x j=y i*y j := by
      by_cases ij : i=j; · subst j; simpa [pow_two] using squares i
      have h := congrArg (fun v : ℝ ↦ v^2) (obs i j ij); dsimp [gap] at h; simp only [sq_abs] at h
      linear_combination (h-squares i-squares j)/2
    by_cases zero : ∀ i,x i=0
    · left; funext i; have h := squares i; rw [zero i] at h ⊢; nlinarith only [h,sq_nonneg (y i)]
    · push Not at zero; obtain ⟨i,nz⟩ := zero
      have h : (x i-y i)*(x i+y i)=0 := by linear_combination squares i
      rcases mul_eq_zero.mp h with e|e
      · left; funext j; have z := prod i j; rw [← sub_eq_zero.mp e] at z
        exact mul_left_cancel₀ nz z
      · right; intro j; have z := prod i j; rw [eq_neg_of_add_eq_zero_right e] at z
        have zz : x i*(x j+y j)=0 := by linear_combination z
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp zz).resolve_left nz)
  · rintro (rfl|h) i j _; · rfl
    rw [gap,gap,h i,h j,← neg_add,abs_neg]
  · let a : Fin 4 → ℝ := ![3/8,-1/8,-1/8,-1/8]; let b : Fin 4 → ℝ := ![-1/8,3/8,-1/8,-1/8]
    refine ⟨a,b,by norm_num [a,Fin.sum_univ_four],by norm_num [b,Fin.sum_univ_four],
      fun h ↦ ?_,⟨0,?_⟩,?_,?_⟩
    · have z := congrFun h 0; norm_num [a,b] at z
    · norm_num [a,b]
    · intro i; fin_cases i <;> norm_num [a,b]
    · intro i j ne; fin_cases i <;> fin_cases j <;> norm_num [gap,a,b] at *

end MathlibExt.Probability.UnsignedPairEventDiscrepancy
