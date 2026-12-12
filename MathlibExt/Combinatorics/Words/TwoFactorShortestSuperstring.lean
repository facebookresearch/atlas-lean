/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # All shortest strings containing two supplied words as contiguous factors -/

@[expose] public section
namespace FactorJoin
open Finset

/-- **An admissible overlap is a suffix of the first word equal to a prefix of the second.**
The empty overlap is always admissible; overlap lengths are bounded by both input lengths.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
prefixes, suffixes and substrings. Defined here. -/
def overlaps {A : Type*} [DecidableEq A] (x y : List A) :=
  (range (min x.length y.length+1)).filter (fun k => x.drop (x.length-k)=y.take k)

/-- **The ordered join appends only the part of the second word beyond a longest overlap.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the substring relation. Defined here. -/
def glue {A : Type*} [DecidableEq A] (x y : List A) :=
  x++y.drop ((overlaps x y).max' ⟨0,by simp [overlaps]⟩)

/-- **At most two candidates suffice for every shortest two-factor superstring.**
If either input contains the other, the containing word is the unique optimum. Otherwise
the only candidates are the two ordered joins; exactly those of smaller length, including
both on a tie, are optimal. This concerns contiguous factors, with repeated letters and
empty words permitted, not scattered subsequences.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
contiguous substrings. Proved here. -/
theorem shortest {A : Type*} [DecidableEq A] (x y : List A) :
    let C : Finset (List A) := if x <:+: y then {y} else
      if y <:+: x then {x} else {glue x y,glue y x}
    let hosts := fun w : List A => x <:+: w ∧ y <:+: w
    (∀ w ∈ C,hosts w) ∧ ∀ w,(hosts w ∧ ∀ z,hosts z → w.length≤z.length) ↔
      w ∈ C ∧ ∀ c ∈ C,w.length≤c.length := by
  classical
  intro C hosts
  have info (a b : List A) : a <+: glue a b ∧ b <:+ glue a b ∧
      ∀ z,a <+: z → b <:+ z → z.length≤a.length+b.length →
        (glue a b).length≤z.length ∧ ((glue a b).length=z.length → glue a b=z) := by
    let O := overlaps a b; have ne : O.Nonempty := ⟨0,by simp [O,overlaps]⟩; let k := O.max' ne
    have km := mem_filter.mp (max'_mem O ne); have lim := mem_range.mp km.1
    have eq : a.drop (a.length-k)=b.take k := km.2
    have suff : b <:+ glue a b := by
      refine ⟨a.take (a.length-k),?_⟩; change _=a++b.drop k
      calc _ = a.take (a.length-k)++(b.take k++b.drop k) := by rw [List.take_append_drop]
           _ = _ := by rw [←eq,←List.append_assoc,List.take_append_drop]
    refine ⟨⟨_,rfl⟩,suff,?_⟩; rintro z ⟨v,hv⟩ ⟨u,hu⟩ len
    obtain rfl := hv.symm; have lengths := congrArg List.length hu
    simp only [List.length_append] at lengths len
    let n := a.length-u.length; have un : u.length+n=a.length := by dsimp [n]; omega
    have cut := congrArg (fun w : List A => (w.drop u.length).take n) hu
    simp only [List.drop_left,List.take_drop,un,List.take_left] at cut
    have om : n ∈ O := mem_filter.mpr ⟨mem_range.mpr (by dsimp [n]; omega),by
      rw [show a.length-n=u.length by omega]; exact cut.symm⟩
    have nk : n≤k := le_max' O n om
    have size : (glue a b).length=a.length+(b.length-k) := by simp [glue,k,O]
    refine ⟨by simp only [List.length_append]; omega,?_⟩; intro same
    have kn : k=n := by simp only [List.length_append] at same; omega
    have tail := congrArg (fun w : List A => w.drop a.length) hu
    rw [List.drop_left,List.drop_append,show a.length-u.length=n from rfl,
      List.drop_eq_nil_of_le (by omega : u.length≤a.length),List.nil_append] at tail
    change a++b.drop k=a++v; rw [kn,tail]
  have good (w) (m : w ∈ C) : hosts w := by
    dsimp [C] at m; split_ifs at m with h g
    · simp only [mem_singleton] at m; subst w; exact ⟨h,List.infix_refl _⟩
    · simp only [mem_singleton] at m; subst w; exact ⟨List.infix_refl _,g⟩
    · simp only [mem_insert,mem_singleton] at m; rcases m with rfl|rfl
      · exact ⟨(info x y).1.isInfix,(info x y).2.1.isInfix⟩
      · exact ⟨(info y x).2.1.isInfix,(info y x).1.isInfix⟩
  have belongs (w) (h : hosts w) (lo : ∀ z,hosts z → w.length≤z.length) : w ∈ C := by
    by_cases a : x <:+: y
    · have e := h.2.eq_of_length_le (lo y ⟨a,List.infix_refl _⟩)
      simp only [C,ite_eq_left a,mem_singleton]; exact e.symm
    by_cases b : y <:+: x
    · have e := h.1.eq_of_length_le (lo x ⟨List.infix_refl _,b⟩)
      simp only [C,ite_eq_right a,ite_eq_left b,mem_singleton]; exact e.symm
    obtain ⟨p,r,xw⟩ := h.1; obtain ⟨q,s,yw⟩ := h.2
    have begin' : p=[] ∨ q=[] := by
      cases p with | nil => simp | cons i p => cases q with
        | nil => simp
        | cons j q =>
          have xx := congrArg List.tail xw; have yy := congrArg List.tail yw
          have le := lo w.tail ⟨⟨p,r,xx⟩,⟨q,s,yy⟩⟩
          simp only [List.length_tail] at le
          have len := congrArg List.length xw; simp at len; omega
    have end' : r=[] ∨ s=[] := by
      by_cases rr : r=[]; · exact Or.inl rr
      by_cases ss : s=[]; · exact Or.inr ss
      have xx := congrArg List.dropLast xw; have yy := congrArg List.dropLast yw
      simp only [List.dropLast_append_of_ne_nil rr,List.dropLast_append_of_ne_nil ss] at xx yy
      have le := lo w.dropLast ⟨⟨p,r.dropLast,xx⟩,⟨q,s.dropLast,yy⟩⟩
      have len := congrArg List.length xw
      simp only [List.length_append] at len; rw [List.length_dropLast] at le
      have pos : 0<r.length := List.length_pos_iff.mpr rr; omega
    have cap := lo (x++y) ⟨(List.prefix_append ..).isInfix,(List.suffix_append ..).isInfix⟩
    simp only [List.length_append] at cap
    simp only [C,ite_eq_right a,ite_eq_right b,mem_insert,mem_singleton]
    rcases begin' with rfl|rfl <;> rcases end' with rfl|rfl
    · simp only [List.nil_append,List.append_nil] at xw; exact (b (xw ▸ h.2)).elim
    · simp only [List.nil_append,List.append_nil] at xw yw
      have z := (info x y).2.2 w ⟨r,xw⟩ ⟨q,yw⟩ cap
      left; exact (z.2 (le_antisymm z.1 (lo _ ⟨(info ..).1.isInfix,(info ..).2.1.isInfix⟩))).symm
    · simp only [List.nil_append,List.append_nil] at xw yw
      have z := (info y x).2.2 w ⟨s,yw⟩ ⟨p,xw⟩ (by omega)
      right; exact (z.2 (le_antisymm z.1 (lo _ ⟨(info ..).2.1.isInfix,(info ..).1.isInfix⟩))).symm
    · simp only [List.nil_append,List.append_nil] at yw; exact (a (yw ▸ h.1)).elim
  refine ⟨good,?_⟩; intro w; constructor
  · rintro ⟨h,lo⟩; exact ⟨belongs w h lo,fun c m => lo _ (good _ m)⟩
  · rintro ⟨m,low⟩; refine ⟨good _ m,?_⟩; intro z hz
    let P := fun n => ∃ v,hosts v ∧ v.length=n
    have ne : ∃ n,P n := ⟨z.length,z,hz,rfl⟩
    obtain ⟨v,vh,vs⟩ := Nat.find_spec ne
    have smallest (q) (qh : hosts q) : v.length≤q.length := vs ▸ Nat.find_min' ne ⟨q,qh,rfl⟩
    exact (low _ (belongs v vh smallest)).trans (smallest _ hz)

end FactorJoin
