/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Overlapping windows in the second factorial moment of a substring count -/

@[expose] public section
namespace WindowPairs
open Finset

/-- **A window constraint specifies letters at a finite set of positions in the full text.**
The given background word is read only on the specified positions. A concrete substring
window uses a consecutive set and places the pattern there in order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
contiguous occurrences. Defined here. -/
abbrev fits {N : Nat} {A : Type*} (D : Finset (Fin N)) (p x : Fin N → A) := ∀ i ∈ D,x i=p i

/-- **The active windows are the indexed pattern demands simultaneously satisfied by one word.**
Different starts remain different indices even when they bear exactly the same pattern.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
word positions. Defined here. -/
abbrev active {N : Nat} {J A : Type*} [Fintype J] [DecidableEq A] (D : J → Finset (Fin N))
    (p : J → Fin N → A) (x : Fin N → A) := univ.filter (fun j => ∀ i ∈ D j,x i=p j i)

/-- **A consistent fixed assignment on a window leaves every other cell free.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies positions and their letters. Proved here. -/
theorem completions {N : Nat} {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset (Fin N)) (f : Fin N → A) :
    (univ.filter (fun x : Fin N → A => ∀ i ∈ S,x i=f i)).card=Fintype.card A^(N-S.card) := by
  let B := univ.filter (fun x : Fin N → A => ∀ i ∈ S,x i=f i)
  let e : B ≃ (↥(Sᶜ) → A) := {
    toFun := fun x i => x.val i
    invFun := fun v => ⟨fun i => if h : i ∈ Sᶜ then v ⟨i,h⟩ else f i,by
      simp only [B,mem_filter,mem_univ,true_and]; intro i m; simp [m]⟩
    left_inv := by intro x; apply Subtype.ext; funext i; by_cases m : i ∈ S
                   · simp [m,(mem_filter.mp x.property).2 i m]
                   · simp [m]
    right_inv := by intro v; funext i; simp [i.property] }
  have eq := Fintype.card_congr e
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_coe,Finset.card_compl,Fintype.card_fin] at eq
  exact eq

/-- **The total match count sums the completion counts of individual windows.**
Divide by the number of full texts to obtain the uniform first moment when that number
is positive. No independence between the windows is assumed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
pattern locations. Proved here. -/
theorem sums {N : Nat} {J A : Type*} [Fintype J] [Fintype A] [DecidableEq A]
    (D : J → Finset (Fin N)) (p : J → Fin N → A) :
    (∑ x : Fin N → A,(active D p x).card)=∑ j,Fintype.card A^(N-(D j).card) := by
  classical
  have each (x : Fin N → A) : (active D p x).card=∑ j,if fits (D j) (p j) x then 1 else 0 := by
    simp [fits,sum_boole,active]
  simp_rw [each]; rw [sum_comm]; apply sum_congr rfl; intro j _
  simpa [fits,sum_boole] using completions (D j) (p j)

/-- **Overlapping patterns give the second factorial moment by a compatibility sieve.**
An ordered pair of different windows contributes zero if it asks even one shared cell
to have different letters. Disjoint windows always pass this test. Repeated occurrences
of the same pattern at different starts must still be checked on their overlap.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
indexed substring occurrences. Proved here. -/
theorem pairs {N : Nat} {J A : Type*} [Fintype J] [Fintype A] [DecidableEq A]
    (D : J → Finset (Fin N)) (p : J → Fin N → A) :
    (∑ x : Fin N → A,(active D p x).card*((active D p x).card-1))=
      ∑ z ∈ (univ : Finset J).offDiag,if ∀ i ∈ D z.1 ∩ D z.2,p z.1 i=p z.2 i then
        Fintype.card A^(N-(D z.1 ∪ D z.2).card) else 0 := by
  classical
  let both (z : J × J) (x : Fin N → A) := fits (D z.1) (p z.1) x ∧ fits (D z.2) (p z.2) x
  have each (x : Fin N → A) : (active D p x).card*((active D p x).card-1)=
      ∑ z ∈ (univ : Finset J).offDiag,if both z x then 1 else 0 := by
    rw [sum_boole,Nat.mul_sub,Nat.mul_one,←offDiag_card]; congr 1; ext ⟨a,b⟩
    simp [mem_offDiag,active,both,fits]; tauto
  simp_rw [each]; rw [sum_comm]; apply sum_congr rfl; intro z _
  let S := D z.1 ∪ D z.2
  let f (i : Fin N) := if i ∈ D z.1 then p z.1 i else p z.2 i
  by_cases ok : ∀ i ∈ D z.1 ∩ D z.2,p z.1 i=p z.2 i
  · rw [ite_eq_left ok]; have eq (x) : both z x ↔ fits S f x := by
      simp only [both,S,fits,mem_union]; constructor
      · rintro ⟨left,right⟩ i (a|b); · simp [f,a,left i a]
        by_cases a : i ∈ D z.1
        · simp [f,a,left i a]
        · simp [f,a,right i b]
      · intro h; constructor
        · intro i m; simpa [f,m] using h i (Or.inl m)
        · intro i m; have e := h i (Or.inr m); by_cases d : i ∈ D z.1
          · simpa [f,d,ok i (mem_inter.mpr ⟨d,m⟩)] using e
          · simpa [f,d] using e
    simp only [eq,sum_boole,Nat.cast_id]; exact completions S f
  · rw [ite_eq_right ok]; apply sum_eq_zero; intro x _; rw [ite_eq_right]; intro h; apply ok
    intro i m; obtain ⟨a,b⟩ := mem_inter.mp m; exact ((h.1 i a).symm.trans (h.2 i b))

/-- **For consecutive starts the overlap contribution is fixed by pattern compatibility and gap.**
For a nonempty pattern of length $m$ in a text of length $n+m$, there are $n+1$ starts.
If two starts are $d$ positions apart, they specify $m+\min(m,d)$ positions in total.
They are compatible precisely when every pair of pattern indices mapped to the same cell
asks for the same letter. The sum counts ordered, distinct occurrences, including overlaps.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
contiguous substrings and positions. Proved here. -/
theorem substring {A : Type*} [Fintype A] [DecidableEq A] (n m : Nat) (pos : 0 < m)
    (pat : Fin m → A) :
    let occurs := fun (x : Fin (n+m) → A) (s : Fin (n+1)) =>
      ∀ j : Fin m,x ⟨s.val+j.val,by omega⟩=pat j
    let C := fun x => (univ.filter (occurs x)).card
    (∑ x,C x)=(n+1)*Fintype.card A^n ∧
    (∑ x,C x*(C x-1))=∑ z ∈ (univ : Finset (Fin (n+1))).offDiag,
      if ∀ u v : Fin m,z.1.val+u.val=z.2.val+v.val → pat u=pat v then
        Fintype.card A^(n-min m (max z.1.val z.2.val-min z.1.val z.2.val)) else 0 := by
  classical
  intro occ C
  let D (s : Fin (n+1)) := univ.filter (fun i : Fin (n+m) => s.val ≤ i.val ∧ i.val<s.val+m)
  let f (s : Fin (n+1)) (i : Fin (n+m)) := pat ⟨(i.val-s.val)%m,Nat.mod_lt _ pos⟩
  have cell (s : Fin (n+1)) (u : Fin m) : f s ⟨s.val+u.val,by omega⟩=pat u := by
    dsimp [f]; congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
  have width (l h : Nat) (hh : h≤n+m) :
      (univ.filter (fun i : Fin (n+m) => l ≤ i.val ∧ i.val<h)).card=h-l := by
    let E := univ.filter (fun i : Fin (n+m) => l ≤ i.val ∧ i.val<h)
    have eq : E.map Fin.valEmbedding=Ico l h := by
      ext j; simp only [E,mem_map,mem_filter,mem_univ,true_and,mem_Ico,Fin.valEmbedding_apply]
      exact ⟨fun ⟨i,bd,eq⟩ => eq ▸ bd,fun bd => ⟨⟨j,by omega⟩,bd,rfl⟩⟩
    simpa only [card_map,Nat.card_Ico] using congrArg Finset.card eq
  have size (s : Fin (n+1)) : (D s).card=m := by
    change (univ.filter _).card=_; rw [width s.val (s.val+m) (by have := s.isLt; omega)]; omega
  have eff (x) : C x=(active D f x).card := by
    change (univ.filter (occ x)).card=(univ.filter _).card
    congr 1; ext s; simp only [mem_filter,mem_univ,true_and]; constructor
    · intro ok i im; obtain ⟨lo,hi⟩ := (mem_filter.mp im).2
      let j : Fin m := ⟨i.val-s.val,by omega⟩; have e : i=⟨s.val+j.val,by omega⟩ := by
        apply Fin.ext; dsimp [j]; omega
      rw [e,cell]; exact ok j
    · intro good j; rw [←cell s j]; apply good
      simp only [D,mem_filter,mem_univ,true_and]; omega
  have agree (s t : Fin (n+1)) : (∀ i ∈ D s ∩ D t,f s i=f t i) ↔
      ∀ u v : Fin m,s.val+u.val=t.val+v.val → pat u=pat v := by
    constructor
    · intro h u v eq
      have same : (⟨s.val+u.val,by omega⟩ : Fin (n+m))=⟨t.val+v.val,by omega⟩ := Fin.ext eq
      rw [←cell s u,←cell t v,←same]; apply h
      simp only [D,mem_inter,mem_filter,mem_univ,true_and]; omega
    · intro h i im; obtain ⟨a,b⟩ := mem_inter.mp im
      obtain ⟨sl,sh⟩ := (mem_filter.mp a).2; obtain ⟨tl,th⟩ := (mem_filter.mp b).2
      dsimp [f]; apply h; simp only [Nat.mod_eq_of_lt (show i.val-s.val<m by omega),
        Nat.mod_eq_of_lt (show i.val-t.val<m by omega)]; omega
  have union (s t : Fin (n+1)) : (D s ∪ D t).card=m+min m (max s.val t.val-min s.val t.val) := by
    let l := max s.val t.val; let h := min (s.val+m) (t.val+m)
    have inter : D s ∩ D t=univ.filter (fun i : Fin (n+m) => l ≤ i.val ∧ i.val<h) := by
      ext i; simp only [D,l,h,mem_inter,mem_filter,mem_univ,true_and,max_le_iff,lt_min_iff]; tauto
    have eq := card_union_add_card_inter (D s) (D t)
    rw [inter,width l h (by dsimp [h]; omega),size,size] at eq
    dsimp [l,h] at eq; omega
  constructor
  · simp_rw [eff]; rw [sums]; simp [size]
  · simp_rw [eff]; rw [pairs]; apply sum_congr rfl; intro z _; simp only [agree,union]
    have e (d : Nat) : n+m-(m+d)=n-d := by omega
    rw [e]

end WindowPairs
