/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Replication slack in a finite set packing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, pp. 73–74; §7.4.2, Definition 7.21, p. 233. Vadhan defines set designs with
bounded intersections and asks for packings. The necessary budget and equality criterion are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PackingReplicationSlack
open Finset
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

/-- **Replication count of a design point.** Count the labeled blocks containing
the point. Blocks are indexed, so identical subsets at two indices are counted twice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, pp. 73–74; §7.4.2, Definition 7.21, p. 233. Vadhan defines set designs by
uniform block size and a pairwise intersection bound. The replication counts refer to a supplied
family. -/
def rep (B : I → Finset V) (x : V) := #{i | x ∈ B i}

/-- **Exact packing-budget slack with integral replications.** Every block has
size $k$ and every distinct ordered pair meets in at most $a$ points. Choose any integer
$q$ (in particular the floor of the mean point replication). The intersection budget
minus its adjacent-integer replication lower bound splits into two nonnegative sums.
One is unused intersection allowance, the other is the sum of $(r-q)(r-q-1)$ over points
with replication $r$. Equality occurs precisely when all distinct intersections saturate
and all replications belong to $\{q,q+1\}$. No positive block size is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, pp. 73–74; §7.4.2, Definition 7.21, p. 233. Vadhan asks for packing
constructions and defines bounded-intersection designs. The necessary slack identity and its
equality cases are proved here. -/
theorem budget (B : I → Finset V) (k a : ℕ) (sz : ∀ i, (B i).card = k)
    (cap : ∀ i j, i ≠ j → (B i ∩ B j).card ≤ a) (q : ℤ) :
    let m : ℤ := Fintype.card I; let d : ℤ := Fintype.card V
    let slack := m*(m-1)*a-(2*q*m*k-d*q*(q+1))
    let excess := fun x ↦ ((rep B x:ℤ)-q)*((rep B x:ℤ)-q-1)
    let deficit := fun i j ↦ if i=j then (0:ℤ) else a-((B i ∩ B j).card:ℤ)
    slack=(∑ i,∑ j,deficit i j)+∑ x,excess x ∧ 0 ≤ slack ∧
      (slack=0 ↔ (∀ i j,i ≠ j → (B i ∩ B j).card=a) ∧ ∀ x,(rep B x:ℤ)=q ∨ (rep B x:ℤ)=q+1) := by
  classical
  intro m d slack excess deficit
  let h := fun i x ↦ if x ∈ B i then (1:ℤ) else 0
  have row i : (∑ x,h i x)=k := by dsimp [h]; simp [← sz i]
  have col x : (∑ i,h i x)=(rep B x:ℤ) := by simp [h,rep]
  have inter i j : ((B i ∩ B j).card:ℤ)=∑ x,h i x*h j x := by
    have setEq : B i ∩ B j = univ.filter (fun x ↦ x ∈ B i ∧ x ∈ B j) := by ext; simp
    rw [setEq,card_filter]; push_cast; apply sum_congr rfl; intro x _
    dsimp [h]; split_ifs <;> simp_all
  have total : (∑ x,(rep B x:ℤ))=m*k := by
    simp_rw [← col]; rw [sum_comm]; simp_rw [row,sum_const,card_univ,nsmul_eq_mul]; rfl
  have squares : (∑ i,∑ j,((B i ∩ B j).card:ℤ))=∑ x,(rep B x:ℤ)^2 := by
    have inner i : (∑ j,∑ x,h i x*h j x)=∑ x,∑ j,h i x*h j x := sum_comm
    simp_rw [inter,inner]; rw [sum_comm]; apply sum_congr rfl; intro x _
    rw [← col,sq,sum_mul]; simp_rw [mul_sum]
  have cell i j : deficit i j=(a:ℤ)-((B i ∩ B j).card:ℤ)-(if i=j then (a:ℤ)-k else 0) := by
    by_cases eq : i=j <;> simp [eq,deficit,sz]
  have defsum : (∑ i,∑ j,deficit i j)=m*(m-1)*a+m*k-(∑ x,(rep B x:ℤ)^2) := by
    simp_rw [cell,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      sum_ite_eq,mem_univ,ite_true,squares]
    simp only [sum_const,card_univ,nsmul_eq_mul]; dsimp [m]; ring
  have ex x : excess x=(rep B x:ℤ)^2-(2*q+1)*rep B x+q*(q+1) := by dsimp [excess]; ring
  have eq : slack=(∑ i,∑ j,deficit i j)+∑ x,excess x := by
    rw [defsum]
    simp_rw [ex,sum_add_distrib,sum_sub_distrib,← mul_sum,total,sum_const,card_univ,nsmul_eq_mul]
    dsimp only [slack,d]; ring
  have fn i j : 0 ≤ deficit i j := by
    dsimp [deficit]; split_ifs with e
    · rfl
    · exact sub_nonneg.mpr (by exact_mod_cast cap i j e)
  have gn x : 0 ≤ excess x := by
    dsimp [excess]; by_cases e : (rep B x:ℤ)≤q
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have fr i : 0 ≤ ∑ j,deficit i j := sum_nonneg fun j _ ↦ fn i j
  have all := sum_nonneg (s := univ) (fun i _ ↦ fr i)
  have all' := sum_nonneg (s := univ) (fun x _ ↦ gn x)
  refine ⟨eq,by omega,⟨?_,?_⟩⟩
  · intro z; have sd : (∑ i,∑ j,deficit i j)=0 := by omega
    have sx : (∑ x,excess x)=0 := by omega
    constructor
    · intro i j ne; have r := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ fr i)).mp sd i (mem_univ _)
      have v := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ fn i j)).mp r j (mem_univ _)
      dsimp [deficit] at v; rw [ite_eq_right ne] at v; exact_mod_cast (sub_eq_zero.mp v).symm
    · intro x; have e := (sum_eq_zero_iff_of_nonneg (fun x _ ↦ gn x)).mp sx x (mem_univ _)
      exact (mul_eq_zero.mp e).imp sub_eq_zero.mp (fun z ↦ by omega)
  · rintro ⟨tight,bal⟩; have zeros i j : deficit i j=0 := by
      by_cases e : i=j <;> simp [deficit,e,tight]
    have zerox x : excess x=0 := by rcases bal x with h|h <;> simp [excess,h]
    simp_rw [zeros,zerox,sum_const_zero,add_zero] at eq; exact eq

end MathlibExt.Combinatorics.PackingReplicationSlack
