/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-step drift from a frozen random successor table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.2, finite random mappings, p. 64. Vadhan uses
fresh walk steps and also views a random function as a joint table. The two-step correction here
compares reusing that table with fresh independent choices under arbitrary row-specific laws.
-/

@[expose] public section
namespace MathlibExt.Probability.FrozenMapTwoStepDrift
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Endpoint mass from one frozen successor table.** For a finite state type and arbitrary
real weights $P(k, v)$, `frozen P i j` is the sum, over all maps $f$ from states to states with
$f(f(i)) = j$, of the product over all states $k$ of the row weights $P(k, f(k))$. When the entries
are nonnegative and every row sums to one, this is the probability of ending at $j$ from $i$ by
applying one independently sampled successor table twice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.2, finite random mappings, p. 64. Vadhan
uses random functions and random walks. This sum is over whole tables, not sequences of fresh
maps. -/
noncomputable def frozen (P : I → I → ℝ) (i j : I) :=
  ∑ f : I → I,if f (f i)=j then ∏ k,P k (f k) else 0

/-- **Exact two-step distance from a walk with fresh transitions.** For finite states
and nonnegative normalized transition rows, reusing the table changes each endpoint mass
by the self-loop probability at the starting state times the difference between a point
mass there and its one-step row. Hence the total variation of the two endpoint laws is
$p(1-p)$ when $p$ is the self-loop probability. Exact agreement occurs iff that probability
is zero or one, even when every other row is nondeterministic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.2, finite random mappings, p. 64. Vadhan's
matrix walk takes fresh steps. This comparison isolates the repeated-row effect, not the
distribution of the first repeat time of a uniform mapping. -/
theorem discrepancy (P : I → I → ℝ) (nn : ∀ i j, 0 ≤ P i j) (rows : ∀ i, (∑ j, P i j) = 1) (i : I) :
    let fresh := fun j ↦ ∑ k,P i k*P k j
    (∀ j,frozen P i j=fresh j+P i i*((if i=j then 1 else 0)-P i j)) ∧
      (∑ j,|frozen P i j-fresh j|)/2=P i i*(1-P i i) ∧
      ((∀ j,frozen P i j=fresh j) ↔ P i i=0 ∨ P i i=1) := by
  classical
  intro fresh
  have cell (k j : I) : (∑ f : I → I,if f i=k ∧ f k=j then ∏ x,P x (f x) else 0)=
      if k=i then (if i=j then P i i else 0) else P i k*P k j := by
    let g := fun x v ↦ if (x=i → v=k) ∧ (x=k → v=j) then P x v else 0
    have term (f : I → I) : (if f i=k ∧ f k=j then ∏ x,P x (f x) else 0)=∏ x,g x (f x) := by
      by_cases h : f i=k ∧ f k=j
      · rw [ite_eq_left h]; apply prod_congr rfl; intro x _; dsimp [g]; split_ifs <;> grind
      · rw [ite_eq_right h]; symm; rcases not_and_or.mp h with u|u
        · exact prod_eq_zero (mem_univ i) (by simp [g,u])
        · exact prod_eq_zero (mem_univ k) (by simp [g,u])
    simp_rw [term]; rw [← Fintype.prod_sum g]; by_cases ki : k=i
    · subst k; have row x : (∑ v,g x v)=if x=i then (if i=j then P i i else 0) else 1 := by
        by_cases h : x=i
        · subst x; by_cases eq : i=j
          · subst j; simp [g]
          · simp only [ite_eq_right eq,g,true_implies]; apply sum_eq_zero; intro v _
            apply ite_eq_right; rintro ⟨l,r⟩; exact eq (l.symm.trans r)
        · simp [g,h,rows]
      simp_rw [row]; simp
    · have row x : (∑ v,g x v)=(if x=i then P i k else 1)*(if x=k then P k j else 1) := by
        by_cases hi : x=i <;> by_cases hk : x=k <;> simp_all [g]
      simp_rw [row,prod_mul_distrib]; simp [ki]
  have form j : frozen P i j=fresh j+P i i*((if i=j then 1 else 0)-P i j) := by
    have split (f : I → I) : (if f (f i)=j then ∏ x,P x (f x) else 0)=
        ∑ k,if f i=k ∧ f k=j then ∏ x,P x (f x) else 0 := by
      rw [sum_eq_single (f i)]; · simp
      · intro k _ ne; simp [Ne.symm ne]
      · simp
    dsimp [frozen]; simp_rw [split]; rw [sum_comm]; simp_rw [cell]; dsimp [fresh]
    rw [← sum_erase_add univ _ (mem_univ i),← sum_erase_add univ (fun k ↦ P i k*P k j) (mem_univ i)]
    have z : (∑ k ∈ univ.erase i,if k=i then (if i=j then P i i else 0) else P i k*P k j)=
        ∑ k ∈ univ.erase i,P i k*P k j := by
      apply sum_congr rfl; intro k hk; exact ite_eq_right (mem_erase.mp hk).1
    rw [z,ite_eq_left rfl]; split_ifs <;> ring
  have pi : P i i ≤ 1 := (single_le_sum (fun j _ ↦ nn i j) (mem_univ i)).trans_eq (rows i)
  have tv j : |frozen P i j-fresh j|=if i=j then P i i*(1-P i i) else P i i*P i j := by
    rw [form,add_sub_cancel_left,abs_mul,abs_of_nonneg (nn i i)]; by_cases eq : i=j
    · subst j; simp [abs_of_nonneg (sub_nonneg.mpr pi)]
    · simp [eq,abs_of_nonneg (nn i j)]
  have rest := sum_erase_add univ (P i) (mem_univ i); rw [rows] at rest
  refine ⟨form,?_,?_⟩
  · simp_rw [tv]; rw [← sum_erase_add univ _ (mem_univ i)]; simp only [ite_true]
    have z : (∑ j ∈ univ.erase i,if i=j then P i i*(1-P i i) else P i i*P i j)=
        ∑ j ∈ univ.erase i,P i i*P i j := by
      apply sum_congr rfl; intro j hj; exact ite_eq_right (Ne.symm (mem_erase.mp hj).1)
    rw [z,← mul_sum]; nlinarith only [congrArg (P i i*·) rest]
  · constructor
    · intro h; have z := tv i; rw [h,sub_self,abs_zero,ite_eq_left rfl] at z
      rcases mul_eq_zero.mp z.symm with u|u; · exact Or.inl u
      exact Or.inr (by linarith)
    · rintro (zero|one) j; · simp [form,zero]
      by_cases eq : i=j; · subst j; simp [form,one]
      have z : P i j=0 := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn i j)).mp
        (show (∑ j ∈ univ.erase i,P i j)=0 by linarith) j (mem_erase.mpr ⟨Ne.symm eq,mem_univ _⟩)
      simp [form,one,eq,z]

end MathlibExt.Probability.FrozenMapTwoStepDrift
