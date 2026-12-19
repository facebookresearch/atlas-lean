/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Directory census from one- and two-deletion collision audits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, collisions among stored keys, pp. 66–67. Vadhan bounds collisions when building a static
dictionary. The deletion-based recovery of the population and its load inventory is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DeletionResidualDirectoryCensus
open Finset
variable {I B : Type*} [Fintype I] [DecidableEq B]

/-- **Load of a named bucket of a fixed directory.** Every key supplies one
address. A uniformly chosen key sees a bucket of load $k$ with multiplicity $k$ times
the number of such buckets, rather than once per bucket.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, collisions among stored keys, pp. 66–67. Vadhan groups stored keys by their hash
addresses. The load is used here for deletion audits. -/
def load (h : I → B) (b : B) := (univ.filter (fun i ↦ h i=b)).card

/-- **Two deletion means recover the missing population size and collision count.**
Start with at least three keys and a positive number of unordered colliding pairs. Delete
one uniform key, or two distinct uniform keys. One deletion removes its number of collision
partners. Two deletions require adding their shared pair back once. The mean residual counts
identify both the key count and the full collision count. For every positive load the
one-deletion histogram then determines its bucket multiplicity, without counting empty buckets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, collisions among stored keys, pp. 66–67. Vadhan counts colliding key pairs in static
hashing. The residual-count identities and the census without a supplied key count are proved
here. -/
theorem census [DecidableEq I] [Fintype B] (h : I → B) (size : 3 ≤ Fintype.card I) :
    let N := (Fintype.card I:ℝ); let d := fun i ↦ (load h (h i):ℝ)-1
    let C := (∑ i,d i)/2
    let R := fun i ↦ C-d i
    let e := fun i j ↦ if h i=h j then (1:ℝ) else 0
    let U := (∑ i,R i)/N
    let V := (∑ i,∑ j ∈ univ.erase i,(C-d i-d j+e i j))/(N*(N-1))
    0 < C → U=C*(N-2)/N ∧ V=C*(N-2)*(N-3)/(N*(N-1)) ∧
      N=(3*U-V)/(U-V) ∧ C=U*N/(N-2) ∧
        ∀ k : ℕ,0 < k → ((univ.filter (fun i ↦ R i=C+1-k)).card:ℝ)=
          k*((univ.filter (fun b ↦ load h b=k)).card:ℝ) := by
  classical
  intro N d C R e U V cp
  have nn : (3:ℝ) ≤ N := by dsimp [N]; exact_mod_cast size
  have n0 : N≠0 := by linarith
  have n1 : N-1≠0 := by linarith
  have n2 : N-2≠0 := by linarith
  have degrees : (∑ i,d i)=2*C := by dsimp only [C]; ring
  have row i : (∑ j ∈ univ.erase i,e i j)=d i := by
    have z := sum_erase_add univ (e i) (mem_univ i)
    have all : (∑ j,e i j)=(load h (h i):ℝ) := by simp [e,load,sum_boole,eq_comm]
    rw [all,show e i i=1 by simp [e]] at z; dsimp only [d]; linarith only [z]
  have one : U=C*(N-2)/N := by
    dsimp only [U,R]; rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,degrees]; dsimp [N]; ring
  have rc (i : I) : ((univ.erase i).card:ℝ)=N-1 := by
    rw [card_erase_of_mem (mem_univ i),card_univ,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card I),Nat.cast_one]
  have inner i : (∑ j ∈ univ.erase i,(C-d i-d j+e i j))=(N-1)*(C-d i)-(2*C-d i)+d i := by
    have s := sum_erase_add univ d (mem_univ i); rw [degrees] at s
    rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,rc,row]; linarith only [s]
  have two : V=C*(N-2)*(N-3)/(N*(N-1)) := by
    have clean i : (∑ j ∈ univ.erase i,(C-d i-d j+e i j))=(N-3)*R i := by
      rw [inner]; dsimp [R]; ring
    have rem : (∑ i,R i)=C*(N-2) := by
      change (∑ i,R i)/N=_ at one; exact (div_left_inj₀ n0).mp one
    dsimp only [V]; simp_rw [clean,← mul_sum,rem]; ring
  have ratio : V*(N-1)=U*(N-3) := by rw [one,two]; field_simp [n0,n1]
  have up : 0 < U := by rw [one]; exact div_pos (mul_pos cp (by linarith)) (by linarith)
  have sep : U-V≠0 := by intro eq; rw [sub_eq_zero.mp eq] at ratio up; nlinarith only [ratio,up]
  refine ⟨one,two,(eq_div_iff sep).mpr (by linear_combination -ratio),?_,?_⟩
  · rw [one]; field_simp [n0,n2]
  · intro k _; have same i : R i=C+1-k ↔ load h (h i)=k := by
      dsimp [R,d]; constructor
      · intro eq; exact_mod_cast (by linarith only [eq] : (load h (h i):ℝ)=k)
      · intro eq; rw [eq]; ring
    simp_rw [same]; let f := fun i : I ↦ if load h (h i)=k then (1:ℝ) else 0
    have s := sum_fiberwise univ h f
    have bucket b : (∑ i ∈ univ.filter (fun i ↦ h i=b),f i)=if load h b=k then (k:ℝ) else 0 := by
      have rep i (hi : i∈univ.filter (fun i ↦ h i=b)) : f i=(if load h b=k then 1 else 0) := by
        dsimp [f]; rw [(mem_filter.mp hi).2]
      rw [sum_congr rfl rep,sum_const,nsmul_eq_mul]; change (load h b:ℝ)*_= _
      by_cases eq : load h b=k <;> simp [eq]
    simp_rw [bucket] at s; dsimp only [f] at s; rw [sum_boole] at s
    rw [← s]; rw [← sum_filter]; simp [nsmul_eq_mul,mul_comm]

end MathlibExt.Combinatorics.DeletionResidualDirectoryCensus
