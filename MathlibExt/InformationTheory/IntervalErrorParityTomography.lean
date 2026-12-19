/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Recovering unknown interval-error endpoints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, bit errors and relative Hamming distance, pp. 132–134. Vadhan compares sent and received
words by coordinate disagreements. The random burst law and its two-site parity inversion are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.IntervalErrorParityTomography
open Finset

/-- **Joint flip mass in endpoint coordinates.** An interval has left endpoint
$i$ and right endpoint $n-1-j$. For the two sites $a-1$ and $n-b$ in increasing order, it
covers both exactly when $i<a$ and $j<b$. On either zero axis the reading is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, bit errors and relative Hamming distance, pp. 132–134. Vadhan defines disagreement of
indexed words. This endpoint-coordinate transform for interval errors is defined here. -/
def joint (w : ℕ → ℕ → ℝ) (a b : ℕ) := ∑ i ∈ range a,∑ j ∈ range b,w i j

/-- **Two-site parity and marginal error readings recover a single random burst.**
Joint flip probability equals half the sum of the two marginal flip probabilities minus
half the odd-parity probability. On the triangular data grid the mixed first difference
recovers each nonempty interval mass. Vanishing axes, nonnegative cell differences and at
most one unit of total mass are also sufficient for realization, the remainder being the
empty burst. Two different length-two burst laws have the same singleton readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, bit errors and relative Hamming distance, pp. 132–134. Vadhan discusses errors at
individual coordinates. The two-site parity audit and reconstruction of the entire single-burst
law are proved here. -/
theorem invert (n : ℕ) (T : ℕ → ℕ → ℝ) :
    let cell := fun (F : ℕ → ℕ → ℝ) i j ↦ F (i+1) (j+1)-F i (j+1)-F (i+1) j+F i j
    let weight := fun w : ℕ → ℕ → ℝ ↦ ∑ i ∈ range n,∑ j ∈ range (n-i),w i j
    let ok := fun w ↦ (∀ i j,i+j < n → 0 ≤ w i j) ∧ weight w ≤ 1
    let agree := fun F G : ℕ → ℕ → ℝ ↦ ∀ a b,a+b ≤ n+1 → F a b=G a b
    (∀ a b c : ℝ,(a+b-(a+b-2*c))/2=c) ∧ (∀ w i j,cell (joint w) i j=w i j) ∧
      ((∃ w,ok w ∧ agree (joint w) T) ↔
        (∀ a,a ≤ n+1 → T a 0=0 ∧ T 0 a=0) ∧ ok (cell T)) ∧
      ∃ u v, joint u 1 2=joint v 1 2 ∧ joint u 2 1=joint v 2 1 ∧ joint u 1 1≠joint v 1 1 ∧
        (∀ i j,0 ≤ u i j ∧ 0 ≤ v i j) ∧
        (∑ i ∈ range 2,∑ j ∈ range (2-i),u i j) ≤ 1 ∧
        (∑ i ∈ range 2,∑ j ∈ range (2-i),v i j) ≤ 1 := by
  classical
  intro cell weight ok agree
  have one w i j : cell (joint w) i j=w i j := by dsimp [cell,joint]; simp_rw [sum_range_succ]; ring
  have rect (F : ℕ → ℕ → ℝ) a b : joint (cell F) a b=F a b-F a 0-F 0 b+F 0 0 := by
    have strip i : (∑ j ∈ range b,cell F i j)=F (i+1) b-F i b-F (i+1) 0+F i 0 := by
      induction b with
      | zero => simp
      | succ b ih => rw [sum_range_succ,ih]; dsimp [cell]; ring
    dsimp only [joint]; simp_rw [strip]; induction a with
    | zero => simp
    | succ a ih => rw [sum_range_succ,ih]; ring
  refine ⟨fun _ _ _ ↦ by ring,one,⟨?_,?_⟩,?_⟩
  · rintro ⟨w,hw,eq⟩; have cells i j (lt : i+j < n) : cell T i j=w i j := by
      rw [← one w i j]; dsimp only [cell]
      rw [eq _ _ (by omega),eq _ _ (by omega),eq _ _ (by omega),eq _ _ (by omega)]
    refine ⟨fun a cap ↦ ⟨?_,?_⟩,fun i j lt ↦ (cells i j lt) ▸ hw.1 i j lt,?_⟩
    · rw [← eq a 0 (by omega)]; simp [joint]
    · rw [← eq 0 a (by omega)]; simp [joint]
    · apply le_trans _ hw.2; apply le_of_eq; dsimp only [weight]; apply sum_congr rfl
      intro i hi; apply sum_congr rfl; intro j hj
      exact cells i j (by have := mem_range.mp hj; omega)
  · rintro ⟨axis,h⟩; refine ⟨cell T,h,?_⟩; intro a b cap
    rw [rect,(axis a (by omega)).1,(axis b (by omega)).2,(axis 0 (by omega)).1]; ring
  · let u := fun i j : ℕ ↦ if i=0 ∧ j=0 then (1/2:ℝ) else 0
    let v := fun i j : ℕ ↦ if i+j=1 then (1/2:ℝ) else 0
    refine ⟨u,v,?_,?_,?_,?_,?_,?_⟩
    all_goals first | (intro i j; dsimp [u,v]; split_ifs <;> norm_num) |
      norm_num [u,v,joint,sum_range_succ]

end MathlibExt.InformationTheory.IntervalErrorParityTomography
