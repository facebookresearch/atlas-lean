/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! # Previous occurrences as a canonical word-renaming signature -/

@[expose] public section
namespace PrevMatch
open Finset

/-- **The previous position is the greatest earlier matching index, stored one-based.**
Zero denotes absence and distinguishes a first occurrence even at index zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed words and contiguous factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes indexed words. Defined here. -/
def last {A : Type*} [DecidableEq A] (x : Nat → A) (i : Nat) :=
  (range i).sup (fun j => if x j=x i then j+1 else 0)

/-- **The back-reference is the positive distance to the most recent equal symbol, or zero.**
Only the prefix ending at the current index is used.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed words and contiguous factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies word positions. Defined here. -/
def back {A : Type*} [DecidableEq A] (x : Nat → A) (i : Nat) :=
  if last x i=0 then 0 else i+1-last x i

private theorem previous {A : Type*} [DecidableEq A] (x : Nat → A) (i : Nat) :
    (last x i=0 ↔ ∀ j < i,x j≠x i) ∧ ∀ k,last x i=k+1 ↔
      k < i ∧ x k=x i ∧ ∀ j < i,x j=x i → j≤k := by
  have up {j} (le : j < i) (e : x j=x i) : j+1≤last x i := by
    have h := le_sup (f:=fun b => if x b=x i then b+1 else 0) (mem_range.mpr le)
    simpa [e,last] using h
  constructor
  · constructor
    · intro e j le h; have := up le h; omega
    · intro no; apply Nat.eq_zero_of_le_zero; apply Finset.sup_le; intro j jm
      simp [no j (mem_range.mp jm)]
  · intro k; constructor
    · intro e; have some' : ∃ j < i,x j=x i ∧ j=k := by
        have h : (range i).Nonempty := by by_contra! no; simp [last,no] at e
        obtain ⟨j,m,hi⟩ := exists_max_image (range i) (fun b => if x b=x i then b+1 else 0) h
        have eq : last x i=(if x j=x i then j+1 else 0) := le_antisymm
          (Finset.sup_le hi) (le_sup (f:=fun b => if x b=x i then b+1 else 0) m)
        split_ifs at eq with a <;> first | exact ⟨j,mem_range.mp m,a,by omega⟩ | omega
      obtain ⟨j,le,h,rfl⟩ := some'; exact ⟨le,h,fun b bl bh => by have := up bl bh; omega⟩
    · rintro ⟨le,e,all'⟩; apply le_antisymm _ (up le e); apply Finset.sup_le; intro j jm
      split_ifs with h; · have := all' j (mem_range.mp jm) h; omega
      omega

/-- **Matching back-references are equivalent to equality under a single permutation of letters.**
Two length-$n$ prefixes use the same alphabet, which need not be finite. Their codes
match precisely when one permutation renames the first prefix into the second. For a
factor starting at $s$, keep a distance if its reference stays inside the factor;
otherwise reset it to zero. Letters outside the finite windows impose no restrictions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed words and contiguous factors, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words and contiguous factors. Proved here. -/
theorem signature {A : Type*} [DecidableEq A] (x y : Nat → A) (n : Nat) :
    ((∀ i < n,back x i=back y i) ↔ ∃ e : Equiv.Perm A,∀ i < n,e (x i)=y i) ∧
    ∀ s j,back (fun i => x (s+i)) j=(if back x (s+j)≤j then back x (s+j) else 0) := by
  have bound (u : Nat → A) (i) : last u i ≤ i := by
    apply Finset.sup_le; intro j m; split_ifs <;> have := mem_range.mp m <;> omega
  have same (i) (h : back x i=back y i) : last x i=last y i := by
    have a := bound x i; have b := bound y i; unfold back at h; split_ifs at h <;> omega
  constructor
  · constructor
    · intro h
      have pattern (i) (hi : i < n) (j) (ji : j ≤ i) : x j=x i ↔ y j=y i := by
        induction i using Nat.strong_induction_on generalizing j with | ind i ih =>
          by_cases e : j=i; · simp [e]
          have le : j < i := by omega
          have v := same i (h i hi); cases eq : last x i with
          | zero => have a := (previous x i).1.1 eq j le; have b := (previous y i).1.1 (v ▸ eq) j le
                    simp [a,b]
          | succ k => obtain ⟨ki,ex,ax⟩ := ((previous x i).2 k).1 eq
                      obtain ⟨_,ey,ay⟩ := ((previous y i).2 k).1 (v ▸ eq)
                      constructor
                      · intro e
                        exact ((ih k ki (by omega) j (ax j le e)).1 (e.trans ex.symm)).trans ey
                      · intro e
                        exact ((ih k ki (by omega) j (ay j le e)).2 (e.trans ey.symm)).trans ex
      have extend (i) (le : i≤n) : ∃ e : Equiv.Perm A,∀ j < i,e (x j)=y j := by
        induction i with
        | zero => exact ⟨Equiv.refl _,by simp⟩
        | succ i ih =>
          obtain ⟨e,ok⟩ := ih (by omega); let s := Equiv.swap (e (x i)) (y i)
          refine ⟨e.trans s,?_⟩; intro j hj; by_cases ji : j=i
          · subst j; simp [s]
          · have less : j < i := by omega
            have eq := ok j less
            by_cases hit : x j=x i
            · have v := (pattern i (by omega) j less.le).1 hit; simp [s,hit,v]
            · have ne := e.injective.ne hit; have no := mt (pattern i (by omega) j less.le).2 hit
              change Equiv.swap _ _ (e (x j))=_
              rw [Equiv.swap_apply_of_ne_of_ne ne (by rw [eq]; exact no),eq]
      exact extend n le_rfl
    · rintro ⟨e,ok⟩ i hi; have v : last x i=last y i := by
        apply sup_congr rfl; intro j jm; have le := mem_range.mp jm
        have iff' : x j=x i ↔ y j=y i := by rw [←ok i hi,←ok j (by omega),e.injective.eq_iff]
        simp [iff']
      simp [back,v]
  · intro s j; let u (i : Nat) := x (s+i); cases eq : last x (s+j) with
    | zero => have no := (previous x _).1.1 eq
              have nil := (previous u j).1.2 (fun i hi h => no (s+i) (by omega) h)
              simp [back,eq,nil,u] at *
    | succ k => obtain ⟨ks,hit,top⟩ := ((previous x _).2 k).1 eq
                by_cases visible : s≤k
                · have local' := ((previous u j).2 (k-s)).2 ⟨by omega,
                    by simpa [u,Nat.add_sub_of_le visible] using hit,
                    fun i hi e => by have := top (s+i) (by omega) e; omega⟩
                  change back u j=_; simp only [back,eq,local']; split_ifs <;> omega
                · have nil := (previous u j).1.2 (fun i hi e => by
                    have := top (s+i) (by omega) e; omega)
                  change back u j=_; simp only [back,eq,nil]; split_ifs <;> omega

end PrevMatch
