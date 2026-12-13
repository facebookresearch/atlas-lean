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
# Recovering ordered chains by deleting keys

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, pp. 66–67. Vadhan studies bucketed static lookup. Weight and
relative-order reconstruction from named omission bills is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.ChainDeletionBillInverse
open Finset

/-- **Successful chain-search bill on retained keys.** Each key contributes its query
weight once for itself and once more for each earlier retained key in its own bucket.
The pair table $c_{ij}$ charges the weight of $j$ precisely when $i$ precedes $j$ in
that bucket, and otherwise charges zero. We separate this table from the base weights
so the deletion accounting applies more generally to signed pair charges.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, pp. 66–67. Vadhan discusses collisions and static dictionary lookup. The
weighted retained-set bill used for deletion experiments is defined here. -/
def bill {I : Type*} (w : I → ℝ) (c : I → I → ℝ) (S : Finset I) :=
  (∑ i ∈ S,w i)+∑ i ∈ S,∑ j ∈ S,c i j

private theorem remove {I : Type*} [DecidableEq I] (w : I → ℝ) (c : I → I → ℝ)
    (S : Finset I) (i : I) (inside : i ∈ S) (diag : c i i = 0) :
    bill w c S-bill w c (S.erase i)=w i+∑ j ∈ S,(c i j+c j i) := by
  let T := S.erase i
  have a := sum_erase_add S w inside
  have b := sum_erase_add S (fun s ↦ ∑ t ∈ S,c s t) inside
  have inner s : (∑ j ∈ S,c s j)=(∑ j ∈ T,c s j)+c s i := (sum_erase_add S (c s) inside).symm
  have z := sum_congr (s₁ := T) rfl (fun s _ ↦ inner s)
  rw [sum_add_distrib] at z; have d := sum_erase_add S (fun s ↦ c s i) inside
  rw [diag,add_zero] at d; unfold bill; rw [sum_add_distrib]; dsimp only [T] at z
  linear_combination -a-b+z+d

/-- **Deletion bills determine all query weights and all observable within-bucket orders.**
Assume finitely many keys with positive weights. The precedence relation means earlier in the
same bucket; it never holds both ways. Compare two models on their full, one-deletion and
two-deletion bills. Equality implies the same weight for every key and the same colliding
unordered pairs. Within a colliding pair of unequal weights it also identifies the earlier key.
Thus equal weights can hide pair order, but no other unequal-weight reversal. No total order
between different buckets, or even transitivity, is needed for this implication.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static hashing, pp. 66–67. Vadhan studies hash buckets in a static dictionary. Joint
recovery of weights and observable precedence from omitted-key charges is derived here. -/
theorem recover {I : Type*} [Fintype I] [DecidableEq I] (w v : I → ℝ) (p q : I → I → Bool)
    (pos : ∀ i, 0 < w i ∧ 0 < v i) (op : ∀ i j, p i j = true → p j i = false)
    (oq : ∀ i j, q i j = true → q j i = false) :
    let C := fun i j ↦ if p i j then w j else 0; let D := fun i j ↦ if q i j then v j else 0
    let fits := fun S ↦ bill w C S=bill v D S
    fits univ → (∀ i,fits (univ.erase i)) → (∀ i j,i≠j → fits ((univ.erase j).erase i)) →
      w=v ∧ (∀ i j,(p i j || p j i)=(q i j || q j i)) ∧ ∀ i j,w i≠w j → p i j=q i j := by
  intro C D fits full one two
  have zero (r : I → I → Bool) (o : ∀ i j,r i j=true → r j i=false) (i : I) : r i i=false := by
    cases h : r i i; · rfl
    have e := o i i h; rw [h] at e; contradiction
  let L := fun i j ↦ C i j+C j i; let M := fun i j ↦ D i j+D j i
  have gain S i (hi : i∈S) (a : fits S) (b : fits (S.erase i)) :
      w i+∑ j ∈ S,L i j=v i+∑ j ∈ S,M i j := by
    have l := remove w C S i hi (by simp [C,zero p op i])
    have m := remove v D S i hi (by simp [D,zero q oq i])
    dsimp only [fits] at a b; rw [a,b] at l; exact l.symm.trans m
  have all i := gain univ i (mem_univ _) full (one i)
  have cross i j : L i j=M i j := by
    by_cases e : i=j; · subst j; simp [L,M,C,D,zero p op i,zero q oq i]
    have h := gain (univ.erase j) i (mem_erase.mpr ⟨e,mem_univ _⟩) (one j) (two i j e)
    have l := sum_erase_add univ (L i) (mem_univ j); have m := sum_erase_add univ (M i) (mem_univ j)
    linear_combination all i-h+l-m
  have weights : w=v := by funext i; have h := all i; simp_rw [cross] at h; linarith only [h]
  subst v
  have info i j : (p i j || p j i)=(q i j || q j i) ∧ (w i≠w j → p i j=q i j) := by
    have h := cross i j; dsimp only [L,M,C,D] at h
    have x := op i j; have y := oq i j; have s := (pos i).1.ne'; have t := (pos j).1.ne'
    cases a : p i j <;> cases b : p j i <;> cases c : q i j <;> cases d : q j i <;> simp_all
  exact ⟨rfl,fun i j ↦ (info i j).1,fun i j ↦ (info i j).2⟩

end MathlibExt.Combinatorics.ChainDeletionBillInverse
