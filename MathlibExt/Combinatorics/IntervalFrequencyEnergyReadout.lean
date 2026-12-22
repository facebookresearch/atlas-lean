/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Address equality from contiguous frequency energies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address collisions, pp. 66–67; §3.6, Problem 3.6, p. 76. Vadhan discusses hash collisions
and the second frequency moment. The interval measurement scheme and its inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.IntervalFrequencyEnergyReadout
open Finset
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Interval frequency energy.** Count ordered coincident position pairs inside
a contiguous block of length $k$ starting at $l$, including a position paired with itself.
Equivalently, sum the squared occurrence counts of the individual letters in that interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address collisions, pp. 66–67; §3.6, Problem 3.6, p. 76. Vadhan considers the second
frequency moment of a stream. The interval readout is defined here. -/
def energy (x : ℕ → A) (l k : ℕ) : ℤ := ∑ a,(∑ j ∈ range k,if x (l+j)=a then (1:ℤ) else 0)^2

private theorem mixed {T : Type*} [Fintype T] [DecidableEq T] (v : ℕ → T) l k :
    energy v l (k+2)+energy v (l+1) k-energy v l (k+1)-energy v (l+1) (k+1)=
    if v l=v (l+k+1) then 2 else 0 := by
  let h := fun i a ↦ if v i=a then (1:ℤ) else 0
  let c := fun i m a ↦ ∑ j ∈ range m,h (i+j) a
  have last i m a : c i (m+1) a=c i m a+h (i+m) a := sum_range_succ ..
  have first i m a : c i (m+1) a=h i a+c (i+1) m a := by
    dsimp [c]; rw [sum_range_succ']; simp [Nat.add_left_comm,add_comm]
  have cell a : (c l (k+2) a)^2+(c (l+1) k a)^2-(c l (k+1) a)^2-(c (l+1) (k+1) a)^2=
      2*h l a*h (l+k+1) a := by rw [first,first l k,last]; rw [show l+1+k=l+k+1 by omega]; ring
  have sum := sum_congr (s₁ := (univ : Finset T)) rfl (fun a _ ↦ cell a)
  simp only [sum_sub_distrib,sum_add_distrib] at sum; dsimp only [energy]; apply sum.trans
  have z a : 2*h l a*h (l+k+1) a=if v l=a then (if v l=v (l+k+1) then 2 else 0) else 0 := by
    dsimp only [h]; split_ifs <;> simp_all
  simp_rw [z]; simp

/-- **Four nested interval readings recover the equality of the endpoint letters.**
Remove either or both boundaries of a block with at least two sites. Its mixed energy
difference is two if the endpoints agree and zero otherwise. Consequently two streams on
possibly different finite alphabets have identical interval energy readings throughout a
finite prefix precisely when they agree on all equality tests between sites in that prefix.
No information about names not present in the prefix is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, address collisions, pp. 66–67; §3.6, Problem 3.6, p. 76. Vadhan discusses hash addresses
and stream frequency moments. The boundary contrast and its inverse on all intervals are proved
here. -/
theorem classify (x : ℕ → A) (y : ℕ → B) (n : ℕ) :
    (∀ l k,energy x l (k+2)+energy x (l+1) k-energy x l (k+1)-energy x (l+1) (k+1)=
      if x l=x (l+k+1) then 2 else 0) ∧
      ((∀ l k,l+k ≤ n → energy x l k=energy y l k) ↔
        ∀ i j,i < n → j < n → (x i=x j ↔ y i=y j)) := by
  classical
  refine ⟨mixed x,⟨?_,?_⟩⟩
  · intro obs; have forward i j (lt : i < j) (cap : j < n) : x i=x j ↔ y i=y j := by
      obtain ⟨k,rfl⟩ : ∃ k,j=i+k+1 := ⟨j-i-1,by omega⟩
      have e := mixed x i k
      rw [obs _ _ (by omega),obs _ _ (by omega),obs _ _ (by omega),obs _ _ (by omega),mixed] at e
      by_cases ex : x i=x (i+k+1) <;> by_cases ey : y i=y (i+k+1) <;> simp_all
    intro i j hi hj; rcases lt_trichotomy i j with a|a|a
    · exact forward i j a hj
    · subst j; simp
    · simpa only [eq_comm] using forward j i a hi
  · intro eq l k; induction k using Nat.strong_induction_on generalizing l with
    | ind k ih =>
      rcases k with _|(_|k)
      · simp [energy]
      · intro _; simp only [energy,sum_range_succ,sum_range_zero,zero_add,add_zero]
        simp only [ite_pow,one_pow,zero_pow (by decide : 2≠0),sum_ite_eq,mem_univ,ite_true]
      · intro cap; have a := mixed x l k; have b := mixed y l k
        rw [ih k (by omega) (l+1) (by omega),ih (k+1) (by omega) l (by omega),
          ih (k+1) (by omega) (l+1) (by omega)] at a
        have tag : (if x l=x (l+k+1) then (2:ℤ) else 0)=(if y l=y (l+k+1) then 2 else 0) :=
          if_congr (eq l (l+k+1) (by omega) (by omega)) rfl rfl
        change energy x l (k+2)=energy y l (k+2); linarith only [a,b,tag]

end MathlibExt.Combinatorics.IntervalFrequencyEnergyReadout
