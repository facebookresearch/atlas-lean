/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic

/-! # Synchronised cuts for blockwise reordering of words -/

@[expose] public section
namespace AnagramCuts
open Finset

/-- **A slice consists of the positions between two half-open cut boundaries.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
contiguous substrings. Defined here. -/
def slice {A : Type*} (s : List A) (i j : Nat) := (s.drop i).take (j-i)

/-- **An internal boundary is balanced when the two prefixes have identical letter multiplicities.**
Neither endpoint is counted as an internal cut. Equal letters at different positions are
not distinguished by the permutation test.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives the
prefix model. Defined here. -/
def balanced {A : Type*} [DecidableEq A] (x y : List A) :=
  (range x.length).filter (fun i => 0 < i ∧ (x.take i).Perm (y.take i))

/-- **The chunk buffer is the largest distance between consecutive selected boundaries.**
Zero and the full length are supplied automatically. If they coincide there is no
nonempty block and the capacity is zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word positions. Defined here. -/
def buffer (n : Nat) (C : Finset Nat) :=
  let B := insert 0 (insert n C)
  ((B ×ˢ B).filter (fun (i,j) => i<j ∧ ∀ h ∈ C,¬(i<h ∧ h<j))).sup (fun p => p.2-p.1)

/-- **All legal shared partitions are subsets of the balanced cuts, which minimize peak buffering.**
A layout is legal when each pair of consecutive boundary positions encloses permuted
blocks on the two sides. Thus the legal layout count is a power of two. Keeping every
balanced cut attains the least possible peak block length; the minimizing layout itself
need not be unique. Empty and repeated-letter inputs are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, prefixes and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
contiguous pieces of words. Proved here. -/
theorem layouts {A : Type*} [DecidableEq A] (x y : List A) (same : x.Perm y) :
    let I := (range x.length).filter (0<·)
    let valid := fun C : Finset Nat => C ⊆ I ∧
      ∀ i ∈ insert 0 (insert x.length C),∀ j ∈ insert 0 (insert x.length C),
        i<j → (∀ h ∈ C,¬(i<h ∧ h<j)) → (slice x i j).Perm (slice y i j)
    (∀ C,valid C ↔ C ⊆ balanced x y) ∧
    (I.powerset.filter valid).card=2^(balanced x y).card ∧
    IsLeast {k | ∃ C,valid C ∧ buffer x.length C=k} (buffer x.length (balanced x y)) := by
  classical
  intro I valid
  let n := x.length
  have chunk (i j : Nat) (le : i≤j) (p : (x.take i).Perm (y.take i)) :
      (slice x i j).Perm (slice y i j) ↔ (x.take j).Perm (y.take j) := by
    have a : x.take j=x.take i++slice x i j := by unfold slice; rw [←List.take_add]; congr 1; omega
    have b : y.take j=y.take i++slice y i j := by unfold slice; rw [←List.take_add]; congr 1; omega
    rw [a,b]; constructor; · exact p.append
    · intro h; apply (List.perm_append_left_iff (y.take i)).1
      exact (p.symm.append_right _).trans h
  have bounds {C : Finset Nat} (sub : C ⊆ I) {i} (m : i ∈ insert 0 (insert n C)) : i≤n := by
    simp only [mem_insert] at m; rcases m with rfl|rfl|v <;> try omega
    exact (mem_range.mp (mem_filter.mp (sub v)).1).le
  have key (C : Finset Nat) : valid C ↔ C ⊆ balanced x y := by
    constructor
    · rintro ⟨sub,ok⟩; have good (j : Nat) (jm : j ∈ insert 0 (insert n C)) :
          (x.take j).Perm (y.take j) := by
        induction j using Nat.strong_induction_on with
        | ind j ih =>
          by_cases z : j=0; · simp [z]
          let P := (insert 0 (insert n C)).filter (· < j)
          have non : P.Nonempty := ⟨0,mem_filter.mpr ⟨mem_insert_self ..,by omega⟩⟩
          obtain ⟨i,im,maxi⟩ := exists_max_image P id non
          obtain ⟨im,lt⟩ := mem_filter.mp im; apply (chunk i j lt.le (ih i lt im)).1
          apply ok i im j jm lt; intro h hm bad
          have e := maxi h (mem_filter.mpr ⟨by simp [hm],bad.2⟩); exact (Nat.not_lt_of_ge e) bad.1
      intro j m; have ij := mem_filter.mp (sub m)
      exact mem_filter.mpr ⟨ij.1,ij.2,good j (by simp [m])⟩
    · intro sub; have isub : C ⊆ I := fun j m =>
        mem_filter.mpr ⟨(mem_filter.mp (sub m)).1,(mem_filter.mp (sub m)).2.1⟩
      have good (j) (m : j ∈ insert 0 (insert n C)) : (x.take j).Perm (y.take j) := by
        rcases mem_insert.mp m with rfl|m; · simp
        rcases mem_insert.mp m with rfl|m
        · change (x.take x.length).Perm (y.take x.length)
          rw [List.take_length,same.length_eq,List.take_length]; exact same
        · exact (mem_filter.mp (sub m)).2.2
      exact ⟨isub,fun i im j jm lt _ => (chunk i j lt.le (good i im)).2 (good j jm)⟩
  have dec {C D : Finset Nat} (cs : C ⊆ I) (ds : D ⊆ I) (sub : C ⊆ D) : buffer n D≤buffer n C := by
    unfold buffer; dsimp only; apply Finset.sup_le; rintro ⟨i,j⟩ m
    obtain ⟨pair,lt,gap⟩ := mem_filter.mp m
    let B := insert 0 (insert n C); have ib := bounds ds (mem_product.mp pair).1
    have jb := bounds ds (mem_product.mp pair).2
    obtain ⟨a,am,ma⟩ := exists_max_image (B.filter (· ≤ i)) id ⟨0,by simp [B]⟩
    obtain ⟨b,bm,mb⟩ := exists_min_image (B.filter (j ≤ ·)) id ⟨n,by simp [B,jb]⟩
    obtain ⟨ab,ai⟩ := mem_filter.mp am; obtain ⟨bb,jb'⟩ := mem_filter.mp bm
    have cover : (a,b) ∈ ((B ×ˢ B).filter (fun (u,v) => u<v ∧ ∀ h ∈ C,¬(u<h ∧ h<v))) := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨ab,bb⟩,by omega,?_⟩; intro h hc bad
      by_cases hi : h ≤ i
      · have hh := ma h (mem_filter.mpr ⟨by simp [B,hc],hi⟩); dsimp at hh bad; omega
      · by_cases hj : j≤h
        · have hh := mb h (mem_filter.mpr ⟨by simp [B,hc],hj⟩); dsimp at hh bad; omega
        · exact gap h (sub hc) ⟨by omega,by omega⟩
    exact (show j-i≤b-a by omega).trans (le_sup (f:=fun p : Nat × Nat => p.2-p.1) cover)
  have all := (key (balanced x y)).2 Subset.rfl
  refine ⟨key,?_,⟨_,all,rfl⟩,?_⟩
  · have eq : I.powerset.filter valid=(balanced x y).powerset := by
      ext C; simp only [mem_filter,mem_powerset,key]
      exact and_iff_right_of_imp (fun h => h.trans all.1)
    rw [eq,card_powerset]
  · rintro k ⟨C,leg,rfl⟩; exact dec leg.1 all.1 ((key C).1 leg)

end AnagramCuts
