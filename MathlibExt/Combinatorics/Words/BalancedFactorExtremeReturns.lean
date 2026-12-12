/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # All longest equal-count intervals in a binary word -/

@[expose] public section
namespace EqualReturns
open Finset

/-- **The balance of a word is its number of true letters minus its number of false letters.**
This signed integer is zero exactly on equal-count words. The balance of an empty prefix
is zero, so prefix positions include the left boundary of the input.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.9, second pumping-lemma example, p. 71,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book discusses
the equal-count language. Defined here. -/
def height (w : List Bool) : Int := (w.count true:Int)-w.count false

/-- **For a prefix boundary, return the first and last boundaries having that same balance.**
Boundary $i$ is just after the first $i$ letters. The inclusive interval of possible
indices contains the boundary itself, including when the input is empty.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.9, second pumping-lemma example, p. 71,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book discusses
the equal-count language. Defined here. -/
def extremes (w : List Bool) (i : Fin (w.length + 1)) : Fin (w.length+1) × Fin (w.length+1) :=
  let S := univ.filter (fun j : Fin (w.length+1) => height (w.take j)=height (w.take i))
  have nonempty : S.Nonempty := ⟨i,by simp [S]⟩
  (S.min' nonempty,S.max' nonempty)

/-- **Every longest equal-count interval begins and ends at the extreme visits to one level.**
The maximum includes zero-length intervals. For ordered legal boundaries the letters in
between have equal counts precisely at equal prefix levels. A candidate has maximum
length exactly when it uses both extremes and their separation equals the largest such
separation. Thus maximum zero means no nonempty equal-count interval exists.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.9, second pumping-lemma example, p. 71,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book discusses
the equal-count language. Proved here. -/
theorem longest (w : List Bool) :
    let N := Fin (w.length+1)
    let span := fun i : N => ((extremes w i).2:Nat)-(extremes w i).1
    let maxLen := univ.sup span
    IsGreatest {n : Nat | ∃ i j : N, i≤j ∧ height ((w.take j).drop i)=0 ∧ n=j.val-i.val} maxLen ∧
    ∀ i j : N, i≤j → ((height ((w.take j).drop i)=0 ∧ j.val-i.val=maxLen) ↔
      i=(extremes w i).1 ∧ j=(extremes w i).2 ∧ span i=maxLen) := by
  intro N span maxLen
  let H := fun i : N => height (w.take i)
  have eq (i j : N) (le : i≤j) : height ((w.take j).drop i)=0 ↔ H i=H j := by
    have cat (a b : List Bool) : height (a++b)=height a+height b := by simp [height]; omega
    have piece := List.take_append_drop i.val (w.take j.val)
    rw [List.take_take, Nat.min_eq_left (show i.val≤j.val from le)] at piece
    have h := congrArg height piece; rw [cat] at h; dsimp [H]; omega
  have bounds (i : N) : H (extremes w i).1=H i ∧ H (extremes w i).2=H i ∧
      ∀ j : N,H j=H i → (extremes w i).1≤j ∧ j≤(extremes w i).2 := by
    let S := univ.filter (fun j : N => H j=H i)
    have h : S.Nonempty := ⟨i,by simp [S]⟩
    change H (S.min' h)=H i ∧ H (S.max' h)=H i ∧ _
    refine ⟨(mem_filter.mp (S.min'_mem h)).2,(mem_filter.mp (S.max'_mem h)).2,?_⟩
    intro j hj; have m : j ∈ S := by simp [S,hj]
    exact ⟨S.min'_le _ m,S.le_max' _ m⟩
  have leMax (i : N) : span i≤maxLen := Finset.le_sup (f:=span) (mem_univ i)
  have top (i j : N) (ord : i≤j) (bal : H i=H j) : j.val-i.val≤span i := by
    have l : ((extremes w i).1:Nat) ≤ i.val := ((bounds i).2.2 i rfl).1
    have r : j.val ≤ ((extremes w i).2:Nat) := ((bounds i).2.2 j bal.symm).2
    dsimp [span]; omega
  constructor
  · constructor
    · obtain ⟨i,_,e⟩ := Finset.exists_mem_eq_sup (s:=(univ : Finset N)) univ_nonempty span
      have a := bounds i; have l := a.2.2 (extremes w i).1 a.1
      exact ⟨_,_,l.2,(eq _ _ l.2).2 (a.1.trans a.2.1.symm),by simpa [maxLen,span] using e⟩
    · rintro z ⟨i,j,ord,bal,rfl⟩; exact (top i j ord ((eq i j ord).1 bal)).trans (leMax i)
  · intro i j ord; rw [eq i j ord]; constructor
    · rintro ⟨bal,len⟩; have s := leMax i; have l := ((bounds i).2.2 i rfl).1
      have r := ((bounds i).2.2 j bal.symm).2; have z := top i j ord bal
      change ((extremes w i).1:Nat) ≤ i.val at l; change j.val ≤ ((extremes w i).2:Nat) at r
      change i.val ≤ j.val at ord
      refine ⟨Fin.ext (by dsimp [span] at *; omega),Fin.ext (by dsimp [span] at *; omega),by omega⟩
    · rintro ⟨a,b,s⟩; exact ⟨b ▸ (bounds i).2.1.symm,by simp only [←s,span,←a,←b]⟩

end EqualReturns
