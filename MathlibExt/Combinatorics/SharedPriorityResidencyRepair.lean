/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Consistency of bucket residents with one global priority

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan describes dictionary writes at hashed
addresses and their collisions. The shared-order residency rule, consistency test and weighted
repair recursion are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.SharedPriorityResidencyRepair
open Finset
variable {I R : Type*} [DecidableEq I]

/-- **Weight of correct resident requests internal to a key set.** Each request
specifies a bucket and a nominated key. It is correct if every other key in that bucket
comes earlier in a common order of writes. Buckets not contained in the current set are
omitted from this subtotal.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan discusses writes to hash addresses
and collisions. This common-order resident score is defined here. -/
def score (req : Finset R) (B : R → Finset I) (w : R → ℕ) (a : R → I) (S : Finset I)
    (rank : I → ℕ) := ∑ r ∈ req,if B r⊆S ∧ (∀ i ∈ B r,i≠a r → rank i < rank (a r)) then w r else 0

private theorem raise (S : Finset I) (j : I) (f : I → ℕ) (inj : Set.InjOn f (↑(S.erase j))) :
    ∃ v : I → ℕ,Set.InjOn v (↑S) ∧ (∀ i ∈ S.erase j,v i=f i) ∧ ∀ i ∈ S.erase j,v i < v j := by
  classical
  let v := Function.update f j (S.sup f+1)
  have top : v j=S.sup f+1 := Function.update_self ..
  have same i (h : i∈S.erase j) : v i=f i := Function.update_of_ne (mem_erase.mp h).1 ..
  have lt i (h : i∈S.erase j) : v i < v j := by
    rw [same _ h,top]; exact Nat.lt_succ_of_le (le_sup (mem_erase.mp h).2)
  refine ⟨v,?_,same,lt⟩; intro i hi k hk eq
  by_cases e : i=j
  · subst i; by_contra ne; exact (lt k (mem_erase.mpr ⟨Ne.symm ne,hk⟩)).ne eq.symm
  by_cases g : k=j; · subst k; exact ((lt i (mem_erase.mpr ⟨e,hi⟩)).ne eq).elim
  have a := mem_erase.mpr ⟨e,hi⟩; have b := mem_erase.mpr ⟨g,hk⟩
  exact inj a b ((same _ a).symm.trans (eq.trans (same _ b)))

/-- **Last-key recursion and the obstruction to exact residency.** Given finite
requests of nonnegative integer weights, each nominating a member of its bucket, consider
orders with distinct priorities on a finite key set. To obtain every attainable internal
score, choose its last key, add the weights of internal requests nominating that key, and
recurse on the other keys. In particular maximizing gives the least weight of changes needed.
For requests entirely contained in the input set, all nominations are simultaneously possible
exactly when every nonempty subset contains a possible last key: no request within the input
orders that key before another member of the subset.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary writes and collisions, pp. 66–67. Vadhan describes hash table writes and their
collisions. This common-priority model, score recursion and exact consistency criterion are
proved here. -/
theorem repair (req : Finset R) (B : R → Finset I) (w : R → ℕ) (a : R → I)
    (member : ∀ r ∈ req, a r ∈ B r) (U : Finset I) :
    let value := fun (S : Finset I) t ↦ ∃ f : I → ℕ,Set.InjOn f (↑S) ∧ score req B w a S f=t
    let gain := fun (S : Finset I) j ↦ ∑ r ∈ req,if B r⊆S ∧ a r=j then w r else 0
    let edge := fun i j ↦ i≠j ∧ ∃ r ∈ req,B r⊆U ∧ i∈B r ∧ a r=j
    (∀ S : Finset I,S.Nonempty → ∀ t,value S t ↔ ∃ j ∈ S,∃ z,value (S.erase j) z ∧ t=z+gain S j) ∧
      ((∃ f : I → ℕ,Set.InjOn f (↑U) ∧ ∀ i ∈ U,∀ j ∈ U,edge i j → f i < f j) ↔
        ∀ S⊆U,S.Nonempty → ∃ j ∈ S,∀ i ∈ S,¬edge j i) := by
  classical
  intro value gain edge
  have combine S j (f v : I → ℕ) (same : ∀ i ∈ S.erase j,v i=f i)
      (last : ∀ i ∈ S.erase j,v i < v j) :
      score req B w a S v=score req B w a (S.erase j) f+gain S j := by
    dsimp [score,gain]; rw [← sum_add_distrib]; apply sum_congr rfl; intro r hr
    have owns := member r hr
    by_cases sub : B r⊆S
    · by_cases hit : j∈B r
      · have no : ¬ B r⊆S.erase j := fun h ↦ (notMem_erase j S) (h hit)
        simp only [sub,no,false_and,true_and,ite_false,zero_add]; split_ifs with ok eq eq
        · rfl
        · exact (not_lt_of_ge (last (a r) (mem_erase.mpr ⟨eq,sub owns⟩)).le
            (ok _ hit (Ne.symm eq))).elim
        · subst j; exact (ok (fun i hi ne ↦ last i (mem_erase.mpr ⟨ne,sub hi⟩))).elim
        · rfl
      · have inside : B r⊆S.erase j := fun i hi ↦ mem_erase.mpr ⟨fun e ↦ hit (e ▸ hi),sub hi⟩
        have ne : a r≠j := fun e ↦ hit (e ▸ owns)
        have cond : (∀ i∈B r,i≠a r → v i < v (a r)) ↔ ∀ i∈B r,i≠a r → f i < f (a r) := by
          constructor <;> intro h i hi e <;>
            simpa only [same _ (inside hi),same _ (inside owns)] using h i hi e
        simp [sub,inside,ne,cond]
    · have no : ¬ B r⊆S.erase j := fun h ↦ sub (h.trans (erase_subset ..)); simp [sub,no]
  constructor
  · intro S ne t; constructor
    · rintro ⟨f,inj,rfl⟩; obtain ⟨j,hj,mx⟩ := exists_max_image S f ne
      have last i (h : i∈S.erase j) : f i < f j := lt_of_le_of_ne (mx _ (mem_erase.mp h).2)
        (fun eq ↦ (mem_erase.mp h).1 (inj (mem_erase.mp h).2 hj eq))
      exact ⟨j,hj,_,⟨f,inj.mono (erase_subset ..),rfl⟩,combine S j f f (by intros; rfl) last⟩
    · rintro ⟨j,hj,z,⟨f,inj,rfl⟩,eq⟩; obtain ⟨v,iv,same,last⟩ := raise S j f inj
      exact ⟨v,iv,(combine _ _ _ _ same last).trans eq.symm⟩
  · constructor
    · rintro ⟨f,_,ok⟩ S sub ne; obtain ⟨j,hj,mx⟩ := exists_max_image S f ne
      exact ⟨j,hj,fun i hi e ↦ (mx i hi).not_gt (ok j (sub hj) i (sub hi) e)⟩
    · intro peel
      suffices all : ∀ S⊆U,∃ f : I → ℕ,Set.InjOn f (↑S) ∧
          ∀ i ∈ S,∀ j ∈ S,edge i j → f i < f j from all U Subset.rfl
      intro S; induction S using Finset.strongInduction with
      | H S ih =>
        intro sub; by_cases ne : S.Nonempty
        · obtain ⟨j,hj,safe⟩ := peel S sub ne
          obtain ⟨f,inj,small⟩ := ih _ (erase_ssubset hj) ((erase_subset ..).trans sub)
          obtain ⟨v,iv,same,last⟩ := raise S j f inj; refine ⟨v,iv,?_⟩; intro i hi k hk e
          by_cases eq : i=j; · subst i; exact (safe k hk e).elim
          have h := mem_erase.mpr ⟨eq,hi⟩; by_cases z : k=j; · subst k; exact last i h
          have z' := mem_erase.mpr ⟨z,hk⟩; rw [same i h,same k z']; exact small i h k z' e
        · rw [not_nonempty_iff_eq_empty.mp ne]; exact ⟨fun _ ↦ 0,by simp,by simp⟩

end MathlibExt.Combinatorics.SharedPriorityResidencyRepair
