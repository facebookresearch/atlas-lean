/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Image
import Mathlib.Tactic

/-! # Permanent shadows for a single-write tape copy -/

@[expose] public section
namespace TapeShadow
open Finset

/-- **A source address reads a finalized earlier cell, an untouched later cell, or a shadow.**
Cells initially hold their own distinct labels and are written once in increasing
address order. A left address denotes a physical cell; a right address reads its
permanently saved initial label. An unavailable shadow is excluded by the caller.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape addresses. The single-write copy semantics is local. Defined here. -/
def label {n : Nat} (src : Fin n → Fin n ⊕ Fin n) (i : Fin n) : Fin n :=
  match src i with
  | .inl j => if _h : j < i then label src j else j
  | .inr j => j
termination_by i.val

/-- **The minimal saved labels and the number of valid address programs follow from local menus.**
Fix the final label wanted at each destination. At its write, count all physical
addresses currently bearing that label and add its shadow if available. Multiply
these counts to obtain the exact number of programs. A desired label must be saved
precisely when some demand for it has no physical representative at its write.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
addressed cells. The shadow and multiplicity statements are local. Proved here. -/
theorem programs {n : Nat} (f : Fin n → Fin n) (S : Finset (Fin n)) :
    let live := fun i : Fin n => univ.filter (fun j => (if j < i then f j else j)=f i)
    let needed := (univ.filter (fun i => live i=∅)).image f
    let allowed := fun s : Fin n → Fin n ⊕ Fin n => ∀ i,∀ j,s i=Sum.inr j → j ∈ S
    let W := univ.filter (fun s => allowed s ∧ ∀ i,label s i=f i)
    W.card=(∏ i,((live i).card+(if f i ∈ S then 1 else 0))) ∧ (W.Nonempty ↔ needed ⊆ S) := by
  classical
  intro live needed allowed W
  let menu := fun i => (live i).disjSum (if f i ∈ S then {f i} else ∅)
  have eq (s : Fin n → Fin n ⊕ Fin n) : s ∈ W ↔ ∀ i,s i ∈ menu i := by
    simp only [W,mem_filter,mem_univ,true_and]; constructor
    · rintro ⟨ok,good⟩ i; have e := good i; rw [label] at e
      cases h : s i with
      | inl j => simp only [h] at e; by_cases ji : j < i
                 · simpa [menu,live,ji,good] using (show f j=f i by simpa [ji,good] using e)
                 · simpa [menu,live,ji] using (show j=f i by simpa [ji] using e)
      | inr j => simp only [h] at e; have m := ok i j h; simp [menu,←e,m]
    · intro all'; constructor
      · intro i j e; have m := all' i; rw [e] at m; dsimp [menu] at m
        split_ifs at m with h <;> simp_all
      · intro i; induction i using WellFoundedLT.induction with
        | ind i ih =>
          have m := all' i; rw [label]; cases e : s i with
          | inl j => rw [e] at m; simp [menu,live] at m
                     change (if _h : j < i then label s j else j)=f i
                     split_ifs with h; · simpa [h,ih j h] using m
                     simpa [h] using m
          | inr j => rw [e] at m; simp only [menu,inr_mem_disjSum] at m
                     split_ifs at m with h
                     · exact mem_singleton.mp m
                     · simp at m
  have setEq : W=Fintype.piFinset menu := by ext s; rw [eq,Fintype.mem_piFinset]
  have c i : (menu i).card=(live i).card+(if f i ∈ S then 1 else 0) := by
    dsimp [menu]; split_ifs <;> simp
  constructor
  · rw [setEq,Fintype.card_piFinset]; exact prod_congr rfl (fun i _ => c i)
  · rw [setEq]; constructor
    · rintro ⟨s,m⟩ j jm; obtain ⟨i,im,rfl⟩ := mem_image.mp jm
      have empty := (mem_filter.mp im).2; have h := Fintype.mem_piFinset.mp m i
      by_contra no; simp [menu,empty,no] at h
    · intro ns; have hit i : (menu i).Nonempty := by
        by_cases h : live i=∅
        · have sv := ns (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,h⟩))
          exact ⟨.inr (f i),by simp [menu,sv]⟩
        · obtain ⟨j,jm⟩ := nonempty_iff_ne_empty.mpr h
          exact ⟨.inl j,by simp [menu,jm]⟩
      exact ⟨fun i => (hit i).choose,Fintype.mem_piFinset.mpr (fun i => (hit i).choose_spec)⟩

end TapeShadow
