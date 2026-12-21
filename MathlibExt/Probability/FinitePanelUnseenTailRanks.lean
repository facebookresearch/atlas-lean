/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Unseen rank tails under sampling without replacement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan samples oracle values for an
average. This exact finite tolerance calculation concerns extreme sampled ranks on a population
with a strict order.
-/

@[expose] public section
namespace MathlibExt.Probability.FinitePanelUnseenTailRanks
open Finset

/-- **Subsets with specified extreme ranks.** In a population numbered from zero to
$N-1$, let $a$ and $b$ count the unused ranks below and above the sample. The two endpoints
are required to be distinct, and the sample contains $r+2$ positions. No replacement or
ties are allowed. The rank encoding does not assume scores are equally spaced.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. Vadhan samples values of a finite
oracle. Here only the order of a sample without replacement matters. -/
def panels (N r a b : ℕ) := ((range N).powersetCard (r+2)).filter (fun S ↦
  a ∈ S ∧ N-1-b ∈ S ∧ ∀ j ∈ S,a ≤ j ∧ j ≤ N-1-b)

/-- **Count samples by the total size of their two unseen tails.** For a feasible total
$u$ leaving at least two ranks in the covered interval, every split $a+b=u$ has the same
number of samples: choose the $r$ internal ranks from the open interval between the two
prescribed extrema. Different splits give disjoint sample families, so multiplying by
$u+1$ gives the exact number with this total. If the interval is too short for $r$ internal
ranks the binomial coefficient is zero. Divide by the size-layer count for a uniform panel.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24. The source motivates finite oracle
sampling. This tolerance-region calculation is combinatorial and concerns the combined omitted
tails rather than mean estimation. -/
theorem tails (N r u : ℕ) (room : u + 2 ≤ N) :
    (∀ a ≤ u,(panels N r a (u-a)).card=(N-u-2).choose r) ∧
    ((range (u+1)).biUnion (fun a ↦ panels N r a (u-a))).card=(u+1)*(N-u-2).choose r := by
  classical
  have atSplit a (ha : a ≤ u) : (panels N r a (u-a)).card=(N-u-2).choose r := by
    let b := N-1-(u-a); have lt : a < b := by dsimp [b]; omega
    have top : b<N := by dsimp [b]; omega
    let F := (Ioo a b).powersetCard r
    let addEnds := fun S : Finset ℕ ↦ insert a (insert b S)
    have avoid S (h : S ∈ F) : a ∉ S ∧ b ∉ S := by
      have sub := (mem_powersetCard.mp h).1
      exact ⟨fun m ↦ (lt_irrefl a) (mem_Ioo.mp (sub m)).1,
        fun m ↦ (lt_irrefl b) (mem_Ioo.mp (sub m)).2⟩
    have imageEq : F.image addEnds=panels N r a (u-a) := by
      ext S; constructor
      · rintro h; obtain ⟨T,hT,rfl⟩ := mem_image.mp h; obtain ⟨na,nb⟩ := avoid _ hT
        obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT; apply mem_filter.mpr
        refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_,?_,?_⟩
        · intro i hi; rcases mem_insert.mp hi with rfl|hi
          · exact mem_range.mpr (lt.trans top)
          · rcases mem_insert.mp hi with rfl|hi
            · exact mem_range.mpr top
            · exact mem_range.mpr ((mem_Ioo.mp (sub hi)).2.trans top)
        · simp [addEnds,lt.ne,na,nb,sz,Nat.add_assoc]
        · exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_insert_self ..)
        · intro j hj; rcases mem_insert.mp hj with rfl|hj
          · exact ⟨le_rfl,lt.le⟩
          · rcases mem_insert.mp hj with rfl|hj
            · exact ⟨lt.le,le_rfl⟩
            · exact ⟨(mem_Ioo.mp (sub hj)).1.le,(mem_Ioo.mp (sub hj)).2.le⟩
      · intro hs; rcases mem_filter.mp hs with ⟨sub,lo,hi,range⟩
        let T := (S.erase a).erase b
        have eq : addEnds T=S := by
          dsimp [addEnds,T]; rw [insert_erase (mem_erase.mpr ⟨lt.ne.symm,hi⟩),insert_erase lo]
        apply mem_image.mpr; refine ⟨T,mem_powersetCard.mpr ⟨?_,?_⟩,eq⟩
        · intro j hj; obtain ⟨jb,hj⟩ := mem_erase.mp hj; obtain ⟨ja,hj⟩ := mem_erase.mp hj
          have e := range j hj; exact mem_Ioo.mpr ⟨lt_of_le_of_ne e.1 ja.symm,lt_of_le_of_ne e.2 jb⟩
        · have sz := (mem_powersetCard.mp sub).2; dsimp [T]
          rw [card_erase_of_mem (mem_erase.mpr ⟨lt.ne.symm,hi⟩),card_erase_of_mem lo]; omega
    rw [← imageEq,card_image_of_injOn]; swap
    · intro S hS T hT eq; have ⟨aS,bS⟩ := avoid S hS; have ⟨aT,bT⟩ := avoid T hT
      have e := congrArg (fun v : Finset ℕ ↦ (v.erase a).erase b) eq
      simpa [addEnds,lt.ne,aS,bS,aT,bT] using e
    rw [card_powersetCard,Nat.card_Ioo]; dsimp [b]; congr 1; omega
  refine ⟨atSplit,?_⟩; rw [card_biUnion]; swap
  · intro a ha b hb diff; apply disjoint_left.mpr; intro S l m
    have p := (mem_filter.mp l).2; have q := (mem_filter.mp m).2
    exact diff (le_antisymm (p.2.2 _ q.1).1 (q.2.2 _ p.1).1)
  calc ∑ a ∈ range (u+1),(panels N r a (u-a)).card = ∑ _a ∈ range (u+1),(N-u-2).choose r :=
         sum_congr rfl fun a ha ↦ atSplit _ (by have := mem_range.mp ha; omega)
       _ = _ := by simp

end MathlibExt.Probability.FinitePanelUnseenTailRanks
