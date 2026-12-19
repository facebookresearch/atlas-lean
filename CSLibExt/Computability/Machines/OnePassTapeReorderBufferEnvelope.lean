/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! # Peak backlog when reordering a one-pass tape stream -/

@[expose] public section
namespace StreamBuffer
open Finset

/-- **A target prefix is available when every label has arrived at least as often as required.**
Multiple occurrences of one label are interchangeable. A read and all outputs it
enables may be processed before charging the buffer for that tick.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered input tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered input cells. This prefix availability model is local. Defined here. -/
def Ready {A : Type*} [DecidableEq A] (s t : List A) (i j : Nat) :=
  ∀ a,(t.take j).count a ≤ (s.take i).count a

open scoped Classical in
/-- **Eager emission is pointwise maximal and gives the same capacity as the inverse read delays.**
Take the largest available output prefix at every read position. It is a feasible
nondecreasing emission schedule and minimizes the backlog at every position at once.
For each target prefix take its earliest possible read position instead. The maximum
read-minus-output lag over those prefixes is exactly the same optimal capacity.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, ordered input tape cells, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
sequential input. The two sharp buffer envelopes are local. Proved here. -/
theorem capacity {A : Type*} [DecidableEq A] (s t : List A) (perm : s.Perm t) :
    let n := s.length; let U := range (n+1)
    let eager := fun i => U.sup (fun j => if Ready s t i j then j else 0)
    let need := fun j => U.inf' (show U.Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
      (fun i => if Ready s t i j then i else n)
    let schedule := fun f : Nat → Nat => f n=n ∧ ∀ i ≤ n,f i ≤ n ∧ Ready s t i (f i) ∧
      ∀ h ≤ n,i ≤ h → f i ≤ f h
    let peak := fun f : Nat → Nat => U.sup (fun i => i-f i)
    schedule eager ∧ (∀ i ≤ n,∀ j ≤ n,Ready s t i j ↔ j ≤ eager i) ∧
      IsLeast {b | ∃ f,schedule f ∧ peak f=b} (peak eager) ∧
      peak eager=U.sup (fun j => need j-j) := by
  classical
  intro n U eager need schedule peak
  have size : t.length=n := perm.length_eq.symm
  have smaller (w : List A) {a b : Nat} (le : a ≤ b) (v : A) :
      (w.take a).count v ≤ (w.take b).count v := by
    have h := (List.take_prefix a (w.take b)).sublist.count_le v
    simpa only [List.take_take,Nat.min_eq_left le] using h
  have mono {i h j k} (r : Ready s t i j) (ih : i ≤ h) (kj : k ≤ j) : Ready s t h k :=
    fun v => (smaller t kj v).trans ((r v).trans (smaller s ih v))
  have zero i : Ready s t i 0 := by intro a; simp
  have full : Ready s t n n := by
    intro a; simpa [show t.take n=t by rw [←size,List.take_length],n] using (perm.count_eq a).ge
  have mem {i} : i ∈ U ↔ i ≤ n := by simp [U]
  have eBound i : eager i ≤ n := by
    apply Finset.sup_le; intro j jm; split <;> first | exact mem.mp jm | omega
  have picked i : Ready s t i (eager i) := by
    obtain ⟨j,jm,top⟩ := exists_max_image U (fun j => if Ready s t i j then j else 0)
      (show U.Nonempty from ⟨0,mem.mpr (Nat.zero_le n)⟩)
    have eq : eager i=if Ready s t i j then j else 0 :=
      le_antisymm (Finset.sup_le top) (le_sup (f:=fun j => if Ready s t i j then j else 0) jm)
    rw [eq]; split_ifs with h
    · exact h
    · exact zero _
  have avail {i j} (jn : j ≤ n) : Ready s t i j ↔ j ≤ eager i := by
    constructor
    · intro yes; simpa only [ite_eq_left yes] using
        (le_sup (f:=fun k => if Ready s t i k then k else 0) (mem.mpr jn))
    · intro le; exact mono (picked i) le_rfl le
  have sched : schedule eager := by
    refine ⟨le_antisymm (eBound _) ((avail le_rfl).1 full),?_⟩; intro i _
    exact ⟨eBound _,picked _,fun h _ ih => (avail (eBound i)).1 (mono (picked i) ih le_rfl)⟩
  have needOk j (jn : j ≤ n) : need j ≤ n ∧ Ready s t (need j) j := by
    obtain ⟨i,im,eq⟩ := exists_mem_eq_inf' (show U.Nonempty from ⟨n,mem.mpr le_rfl⟩)
      (fun i => if Ready s t i j then i else n)
    change need j=_ at eq; rw [eq]; split_ifs with h
    · exact ⟨mem.mp im,h⟩
    · exact ⟨le_rfl,mono full le_rfl jn⟩
  have adj {i j} (iN : i ≤ n) (jN : j ≤ n) : need j ≤ i ↔ j ≤ eager i := by
    rw [←avail jN]; constructor
    · intro h; exact mono (needOk j jN).2 h le_rfl
    · intro ok; simpa only [ite_eq_left ok] using
        (Finset.inf'_le (fun k => if Ready s t k j then k else n) (mem.mpr iN))
  refine ⟨sched,fun _ _ _ h => avail h,⟨⟨eager,sched,rfl⟩,?_⟩,?_⟩
  · rintro b ⟨f,h,rfl⟩; apply Finset.sup_le; intro i m; have v := h.2 i (mem.mp m)
    exact (Nat.sub_le_sub_left ((avail v.1).1 v.2.1) i).trans (le_sup (f:=fun i => i-f i) m)
  · apply le_antisymm
    · apply Finset.sup_le; intro i im; by_cases e : eager i=n
      · rw [e]; exact Nat.sub_eq_zero_of_le (mem.mp im) ▸ Nat.zero_le _
      · let j := eager i+1; have jn : j ≤ n := by dsimp [j]; have := eBound i; omega
        have h : i < need j := by
          by_contra! no; have v := (adj (mem.mp im) jn).1 no; dsimp [j] at v; omega
        have le := le_sup (f:=fun j => need j-j) (mem.mpr jn); dsimp [j] at *; omega
    · apply Finset.sup_le; intro j jm; by_cases z : need j=0
      · simp [z]
      · let i := need j-1; have inn : i ≤ n := by have := (needOk j (mem.mp jm)).1; dsimp [i]; omega
        have h : eager i<j := by
          by_contra! no; have v := (adj inn (mem.mp jm)).2 no; dsimp [i] at v; omega
        have le := le_sup (f:=fun i => i-eager i) (mem.mpr inn); change _ ≤ peak eager at le
        dsimp [i] at *; omega

end StreamBuffer
