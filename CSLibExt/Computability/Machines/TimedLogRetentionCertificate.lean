/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Optimal single-head retention of weighted tape checkpoints -/

@[expose] public section
namespace RetainHead
open Finset

/-- **Two successive reads must fit the elapsed number of unit head moves.**
A head may wait. Checkpoints have their supplied linear order, which also orders their
timestamps; two readings at the same time are compatible only at the same cell.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape addresses and local moves. The compatibility test is local. Defined here. -/
def Fits {I : Type*} [LinearOrder I] (t x : I → Int) (S : Finset I) :=
  ∀ i ∈ S,∀ j ∈ S, i ≤ j → |x i-x j|≤t j-t i

open scoped Classical in
/-- **The optimum through a checkpoint separates into independent left and right scores.**
Take a finite ordered log with nondecreasing integer times and arbitrary cell
addresses. A kept sublog is feasible exactly when it lies on a single unit-speed
integer path. A checkpoint occurs in an optimum exactly when its through-score
attains the unrestricted optimum. The two side optima count that named checkpoint
twice and its weight is subtracted once. The empty sublog has score zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape-head motion. The optimal retention law is local. Proved here. -/
theorem optimum {I : Type*} [Fintype I] [LinearOrder I] (t x : I → Int) (ordered : Monotone t)
    (w : I → Nat) :
    let score := fun S : Finset I => ∑ j ∈ S,w j
    let feasible := fun S : Finset I =>
      ∃ p : Int → Int,(∀ a b,|p a-p b|≤|a-b|) ∧ ∀ i ∈ S,p (t i)=x i
    let pool := univ.filter feasible
    let best := fun U : Finset (Finset I) => U.sup score
    ∀ j,let atJ := pool.filter (j ∈ ·)
          let L := atJ.filter (fun S => ∀ i ∈ S, i ≤ j)
          let R := atJ.filter (fun S => ∀ i ∈ S, j ≤ i)
          best atJ+w j=best L+best R ∧
            ((∃ S ∈ pool,j ∈ S ∧ score S=best pool) ↔ best pool+w j=best L+best R) := by
  classical
  intro score feasible pool best
  have physical S : Fits t x S ↔ feasible S := by
    constructor
    · intro h; by_cases ne : S.Nonempty
      · let p := fun a => S.sup' ne (fun i => x i-|a-t i|)
        have lip a b : p a≤p b+|a-b| := by
          apply Finset.sup'_le; intro i m; have bound := le_sup' (fun i => x i-|b-t i|) m
          have tri := abs_sub_le b a (t i); rw [abs_sub_comm b a] at tri; dsimp only [p]; omega
        refine ⟨p,fun a b => (abs_sub_le_iff).2 ⟨by linarith [lip a b],
          by linarith [lip b a,abs_sub_comm b a]⟩,?_⟩
        intro i im; apply le_antisymm
        · apply Finset.sup'_le; intro j jm; rcases le_total i j with le|le
          · have z := h i im j jm le; rw [abs_sub_comm,abs_le] at z
            rw [abs_of_nonpos (sub_nonpos.mpr (ordered le))]; omega
          · have z := h j jm i im le; rw [abs_le] at z
            rw [abs_of_nonneg (sub_nonneg.mpr (ordered le))]; omega
        · exact (by simpa only [sub_self,abs_zero,sub_zero] using
            (le_sup' (fun j => x j-|t i-t j|) im))
      · exact ⟨fun _ => 0,by simp,fun i im => (ne ⟨i,im⟩).elim⟩
    · rintro ⟨p,lip,read⟩ i im j jm le; have h := lip (t i) (t j)
      rwa [read _ im,read _ jm,abs_of_nonpos (sub_nonpos.mpr (ordered le)),neg_sub] at h
  have mem S : S ∈ pool ↔ Fits t x S := by simp [pool,←physical]
  have mono {S U : Finset I} (sub : S ⊆ U) (h : Fits t x U) : Fits t x S :=
    fun i im j jm le => h i (sub im) j (sub jm) le
  intro j U L R
  have sing : ({j} : Finset I) ∈ U := mem_filter.mpr ⟨(mem _).2 (by simp [Fits]),by simp⟩
  have split (S) (sm : S ∈ U) : score S+w j≤best L+best R := by
    obtain ⟨p,jm⟩ := mem_filter.mp sm; let A := S.filter (· ≤ j); let B := S.filter (j ≤ ·)
    have am : A ∈ L := mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem _).2 (mono (filter_subset ..) ((mem _).1 p)),by simp [A,jm]⟩,
        fun _ m => (mem_filter.mp m).2⟩
    have bm : B ∈ R := mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem _).2 (mono (filter_subset ..) ((mem _).1 p)),by simp [B,jm]⟩,
        fun _ m => (mem_filter.mp m).2⟩
    have union : A ∪ B=S := by ext i; simp [A,B]; grind
    have inter : A ∩ B={j} := by ext i; simp [A,B]; grind
    have eq := sum_union_inter (s₁:=A) (s₂:=B) (f:=w); rw [union,inter,sum_singleton] at eq
    exact eq.le.trans (Nat.add_le_add (le_sup (f:=score) am) (le_sup (f:=score) bm))
  obtain ⟨A,am,al⟩ := exists_mem_eq_sup L ⟨{j},mem_filter.mpr ⟨sing,by simp⟩⟩ score
  obtain ⟨B,bm,br⟩ := exists_mem_eq_sup R ⟨{j},mem_filter.mpr ⟨sing,by simp⟩⟩ score
  obtain ⟨au,left⟩ := mem_filter.mp am; obtain ⟨bu,right⟩ := mem_filter.mp bm
  obtain ⟨ap,ja⟩ := mem_filter.mp au; obtain ⟨bp,jb⟩ := mem_filter.mp bu
  have fit : Fits t x (A ∪ B) := by
    intro i im k km ik; rcases mem_union.mp im with iA|iB <;> rcases mem_union.mp km with kA|kB
    · exact (mem _).1 ap i iA k kA ik
    · have l := (mem _).1 ap i iA j ja (left _ iA); have r := (mem _).1 bp j jb k kB (right _ kB)
      exact (abs_sub_le (x i) (x j) (x k)).trans (by omega)
    · have e : i=k := by have := right _ iB; have := left _ kA; exact le_antisymm ik (by order)
      simp [e]
    · exact (mem _).1 bp i iB k kB ik
  have one : A ∩ B={j} := by ext i; simp only [mem_inter,mem_singleton]; grind
  have eq := sum_union_inter (s₁:=A) (s₂:=B) (f:=w); rw [one,sum_singleton] at eq
  have low := le_sup (f:=score) (s:=U) (mem_filter.mpr ⟨(mem _).2 fit,mem_union_left _ ja⟩)
  obtain ⟨S,sm,win⟩ := exists_mem_eq_sup U ⟨_,sing⟩ score
  have upper := split S sm; change best U=score S at win; change score (A ∪ B)≤best U at low
  change score (A ∪ B)+w j=score A+score B at eq
  change best L=score A at al; change best R=score B at br
  have e : best U+w j=best L+best R := by omega
  refine ⟨e,?_⟩; rw [←e,Nat.add_right_cancel_iff]; constructor
  · rintro ⟨T,tp,jt,h⟩; have le := le_sup (f:=score) (s:=U) (mem_filter.mpr ⟨tp,jt⟩)
    have up := le_sup (f:=score) (mem_filter.mp sm).1
    change _≤best U at le; change score S≤best pool at up; omega
  · intro h; exact ⟨S,(mem_filter.mp sm).1,(mem_filter.mp sm).2,win.symm.trans h.symm⟩

end RetainHead
