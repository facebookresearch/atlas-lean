/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Dictionary identification by threshold count queries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan discusses dictionary writes and
collisions. The heavy-bucket observation, interaction test and threshold recovery are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BucketQuotaOracleReconstruction
open Finset
variable {K B : Type*} [Fintype K] [Fintype B] [DecidableEq B] [DecidableEq K]

/-- **Number of heavy buckets on a marked subset.** Each address contributes one
when sufficiently many of its resident keys are marked. Only the aggregate count is observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan discusses keys that hash to the same
address. This marked-subset threshold oracle is defined here. -/
def heavy (h : K → B) (q : B → ℕ) (S : Finset K) :=
  ∑ b, if q b≤(S.filter (fun i ↦ h i=b)).card then 1 else 0

/-- **Identification of collision classes and their positive quotas.** For a finite
dictionary suppose every quota is positive and the quota at each occupied address is no
larger than its load. For two distinct keys there is a marking of the other keys such that
adding the second changes the first key's pivotal status exactly when they collide. Within
each recovered class its quota is the smallest size of a marking giving a positive count.
No reconstruction of the names or thresholds of empty buckets is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan describes dictionary hashing and
collisions. Recovery from aggregate threshold-count queries is proved here. -/
theorem identify (h : K → B) (q : B → ℕ) (pos : ∀ b, 0 < q b)
    (fits : ∀ i, q (h i) ≤ (univ.filter (fun j ↦ h j = h i)).card) :
    let F := fun i ↦ univ.filter (fun j ↦ h j=h i); let H := heavy h q
    let pivotal := fun S i ↦ H S<H (insert i S)
    (∀ i j,i≠j → (h i=h j ↔ ∃ S : Finset K,i∉S ∧ j∉S ∧ ¬(pivotal S i ↔ pivotal (insert j S) i))) ∧
      ∀ i,IsLeast {m | ∃ S ⊆ F i,S.card=m ∧ 0<H S} (q (h i)) := by
  classical
  intro F H pivotal; let load := fun (S : Finset K) b ↦ (S.filter (fun j ↦ h j=b)).card
  have add (S : Finset K) i (out : i∉S) b :
      load (insert i S) b=load S b+(if h i=b then 1 else 0) := by
    dsimp [load]; by_cases eq : h i=b <;> simp [filter_insert,eq,out]
  have pivot (S : Finset K) i (ni : i∉S) : pivotal S i ↔ load S (h i)+1=q (h i) := by
    let f := fun (T : Finset K) b ↦ if q b≤load T b then 1 else (0:ℕ)
    have rest : (∑ b ∈ univ.erase (h i),f (insert i S) b)=(∑ b ∈ univ.erase (h i),f S b) := by
      apply sum_congr rfl; intro b hb; have ne := (mem_erase.mp hb).1.symm; simp [f,add S i ni,ne]
    change (∑ b,f S b)<(∑ b,f (insert i S) b) ↔ _
    rw [← sum_erase_add univ (f S) (mem_univ (h i)),
      ← sum_erase_add univ (f (insert i S)) (mem_univ (h i)),rest]
    simp only [Nat.add_lt_add_iff_left,f,add S i ni,ite_true]; split_ifs <;> omega
  have pure i (S : Finset K) (sub : S⊆F i) : H S=if q (h i)≤S.card then 1 else 0 := by
    dsimp [H,heavy]; rw [sum_eq_single (h i)]
    · have eq : S.filter (fun j ↦ h j=h i)=S :=
        filter_eq_self.mpr (fun j hj ↦ (mem_filter.mp (sub hj)).2)
      rw [eq]
    · intro b _ ne; have empty : S.filter (fun j ↦ h j=b)=∅ := by
        apply filter_eq_empty_iff.mpr; intro j hj; rw [(mem_filter.mp (sub hj)).2]; exact ne.symm
      simp [empty,(pos b).ne']
    · simp
  constructor
  · intro i j ne; constructor
    · intro same; let T := ((F i).erase i).erase j
      have ii : i∈F i := by simp [F]
      have jj : j∈(F i).erase i := by simp [F,same,ne.symm]
      have ct : T.card=(F i).card-1-1 := by simp only [T,card_erase_of_mem jj,card_erase_of_mem ii]
      have avail := fits i; change q (h i)≤(F i).card at avail
      obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show q (h i)-2≤T.card by omega)
      have ni : i∉S := fun hi ↦ (mem_erase.mp (mem_erase.mp (sub hi)).2).1 rfl
      have nj : j∉S := fun hj ↦ (mem_erase.mp (sub hj)).1 rfl
      have inF : S⊆F i := fun k hk ↦ (mem_erase.mp (mem_erase.mp (sub hk)).2).2
      have loadS : load S (h i)=S.card := congrArg Finset.card
        (filter_eq_self.mpr (fun j hj ↦ (mem_filter.mp (inF hj)).2))
      refine ⟨S,ni,nj,?_⟩
      rw [pivot S i ni,pivot _ i (by simp [ni,ne]),add S j nj,ite_eq_left same.symm,loadS,sz];
      have qp := pos (h i); omega
    · rintro ⟨S,ni,nj,neq⟩; by_contra n; apply neq
      rw [pivot S i ni,pivot _ i (by simp [ni,ne]),add S j nj,ite_eq_right (Ne.symm n),add_zero]
  · intro i; obtain ⟨S,ss,sz⟩ := exists_subset_card_eq (fits i)
    refine ⟨⟨S,ss,sz,by rw [pure _ _ ss,sz]; simp⟩,?_⟩
    rintro m ⟨T,sub,rfl,good⟩; rw [pure _ _ sub] at good; split_ifs at good <;> omega

end MathlibExt.Combinatorics.BucketQuotaOracleReconstruction
