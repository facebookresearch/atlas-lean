/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Which distinct-letter range tables come from a word? -/

@[expose] public section
namespace RangeKinds
open Finset

/-- **A range count is the number of different labels at positions in a half-open interval.**
Clocks outside the word are allowed: the definition intersects the given range with
the actual positions. Realizability tests below use only in-range endpoints.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives word
indices and substrings. The diversity observable is local. Defined here. -/
def count {n : Nat} {A : Type*} [DecidableEq A] (x : Fin n → A) (l r : Nat) :=
  ((univ.filter (fun i : Fin n => l ≤ i.val ∧ i.val < r)).image x).card

/-- **A predecessor link is the break between zero and one in a range extension column.**
For $i<j$, appending position $j$ adds no new label to the range starting at $i$ but
adds one to the range starting at $i+1$. This observation proposes that $i$ is the
last earlier occurrence of the new label. Malformed tables need not define a word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
indexed substrings. This link test is local. Defined here. -/
def Link {n : Nat} (T : Nat → Nat → Nat) (i j : Fin n) :=
  i < j ∧ T i.val (j.val+1)=T i.val j.val ∧ T (i.val+1) (j.val+1)=T (i.val+1) j.val+1

open scoped Classical in
/-- **Local extension checks on the predecessor quotient recognize and count all realizing words.**
Identify positions joined by column breaks. The diagonal must be zero. On extending
any in-range interval, the tabulated gain must be zero or one according as the new
class occurs earlier in that interval or not. If those checks pass, assign different
letters to the quotient classes; every realization arises exactly once. If they fail,
there is no realization. Insufficient alphabet size gives a zero falling factorial.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, positions and substrings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite word positions. The inversion is local. Proved here. -/
theorem realization (A : Type*) [Fintype A] [DecidableEq A] (n : Nat) (T : Nat → Nat → Nat) :
    let Q := Quot (@Link n T); let q := Quot.mk (@Link n T)
    let fits := fun (x : Fin n → A) => ∀ l r,l ≤ r → r ≤ n → count x l r=T l r
    let agrees := (∀ l ≤ n,T l l=0) ∧ ∀ l (j : Fin n),l ≤ j.val →
      T l (j.val+1)=T l j.val+(if ∃ i : Fin n,l ≤ i.val ∧ i < j ∧ q i=q j then 0 else 1)
    (∀ x,fits x → ∀ i j,x i=x j ↔ q i=q j) ∧
      Nat.card {x // fits x}=
        (if agrees then (Fintype.card A).descFactorial (Nat.card Q) else 0) := by
  classical
  intro Q q fits agrees
  let vals (x : Fin n → A) (l r) := (univ.filter (fun i : Fin n => l ≤ i.val ∧ i.val < r)).image x
  have ext (x : Fin n → A) (l) (j : Fin n) (le : l ≤ j.val) : count x l (j.val+1)=count x l j.val+
      (if ∃ i : Fin n,l ≤ i.val ∧ i < j ∧ x i=x j then 0 else 1) := by
    have eq : vals x l (j.val+1)=insert (x j) (vals x l j.val) := by
      ext a; simp only [vals,mem_image,mem_filter,mem_univ,true_and,mem_insert]; constructor
      · rintro ⟨i,⟨lo,hi⟩,rfl⟩; by_cases h : i=j
        · exact Or.inl (congrArg x h)
        · exact Or.inr ⟨i,⟨lo,by have en : i.val≠j.val := fun c => h (Fin.ext c); omega⟩,rfl⟩
      · rintro (rfl|⟨i,⟨lo,hi⟩,rfl⟩)
        · exact ⟨j,⟨le,by omega⟩,rfl⟩
        · exact ⟨i,⟨lo,by omega⟩,rfl⟩
    have m : x j ∈ vals x l j.val ↔ ∃ i : Fin n,l ≤ i.val ∧ i < j ∧ x i=x j := by
      simp only [vals,mem_image,mem_filter,mem_univ,true_and]
      exact exists_congr (fun _ => and_assoc)
    change (vals x l (j.val+1)).card=(vals x l j.val).card+_; rw [eq]
    by_cases h : x j ∈ vals x l j.val
    · simp [h,m.mp h]
    · rw [ite_eq_right (fun v => h (m.mpr v)),card_insert_of_notMem h]
  have recovery (x) (fit : fits x) : ∀ i j,x i=x j ↔ q i=q j := by
    have link (i j : Fin n) : Link T i j ↔ i < j ∧ x i=x j ∧ ∀ k,i < k → k < j → x k≠x j := by
      dsimp [Link]; by_cases ij : i < j
      · have le : i.val ≤ j.val := ij.le; have lt : i.val+1 ≤ j.val := ij
        rw [←fit _ _ (by omega) (by omega),←fit _ _ le j.isLt.le,←fit _ _ (by omega) (by omega),
          ←fit _ _ lt j.isLt.le,ext _ _ _ le,ext _ _ _ lt]
        split_ifs <;> grind [Fin.lt_def,Fin.ext_iff]
      · simp [ij]
    let decode := Quot.lift x (fun a b h => ((link a b).1 h).2.1)
    have reach (j : Fin n) : ∀ i,i.val ≤ j.val → x i=x j → q i=q j := by
      induction h : j.val using Nat.strong_induction_on generalizing j with | ind v rec =>
        intro i le same; by_cases eq : i=j; · rw [eq]
        let earlier := univ.filter (fun k : Fin n => k < j ∧ x k=x j)
        have ij : i ≤ j := (show i.val ≤ j.val by omega)
        have im : i ∈ earlier := mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne ij eq,same⟩
        let k := earlier.max' ⟨i,im⟩; have km : k ∈ earlier := max'_mem ..
        obtain ⟨kj,xk⟩ := (mem_filter.mp km).2
        have near : Link T k j := (link k j).2 ⟨kj,xk,by
          intro c kc cj xc; exact kc.not_ge (le_max' _ _ (mem_filter.mpr ⟨mem_univ _,cj,xc⟩))⟩
        have ik := rec k.val (by omega) k rfl i (le_max' _ _ im) (same.trans xk.symm)
        exact ik.trans (Quot.sound (r:=@Link n T) near)
    intro i j; constructor
    · intro e; rcases le_total i.val j.val with l|l
      · exact reach j i l e
      · exact (reach i j l e.symm).symm
    · exact congrArg decode
  have diag (x : Fin n → A) (l) : count x l l=0 := by simp [count]
  have check (x : Fin n → A) (classes : ∀ i j,x i=x j ↔ q i=q j) : fits x ↔ agrees := by
    have one (l) (j : Fin n) (le : l ≤ j.val) : count x l (j.val+1)=count x l j.val+
        (if ∃ i : Fin n,l ≤ i.val ∧ i < j ∧ q i=q j then 0 else 1) := by
      simpa only [classes] using ext x l j le
    constructor
    · intro fit; refine ⟨fun l lim => (fit l l le_rfl lim).symm.trans (diag x l),?_⟩
      intro l j le; rw [←fit _ _ (by omega) (by omega),←fit _ _ le j.isLt.le,one _ _ le]
    · intro h l r le lim; induction r with
      | zero =>
        have eq : l=0 := by omega
        subst l; rw [diag,h.1 0 lim]
      | succ r ih => by_cases eq : l=r+1
                     · subst l; rw [diag,h.1 _ lim]
                     · let j : Fin n := ⟨r,by omega⟩
                       have below : l ≤ j.val := (show l ≤ r by omega)
                       have z := h.2 l j below
                       rw [show r+1=j.val+1 from rfl,one l j below,z,ih (by omega) (by omega)]
  refine ⟨recovery,?_⟩; by_cases ok : agrees
  · let send (f : Q ↪ A) : {x // fits x} := ⟨f ∘ q,(check _ (fun i j => f.injective.eq_iff)).2 ok⟩
    have bij : Function.Bijective send := by
      constructor
      · intro f g e; apply Function.Embedding.ext; intro c
        induction c using Quot.inductionOn with | _ i =>
          exact congrFun (congrArg Subtype.val e) i
      · rintro ⟨x,h⟩; have same := recovery x h
        let f : Q → A := Quot.lift x (fun i j e => (same i j).2 (Quot.sound (r:=@Link n T) e))
        have inj : Function.Injective f := by
          intro u v; induction u using Quot.inductionOn with | _ i =>
            induction v using Quot.inductionOn with | _ j => exact (same i j).1
        exact ⟨⟨f,inj⟩,rfl⟩
    rw [ite_eq_left ok,←Nat.card_congr (Equiv.ofBijective send bij)]; let _ := Fintype.ofFinite Q
    simp [Nat.card_eq_fintype_card,Fintype.card_embedding_eq]
  · have empty : IsEmpty {x // fits x} :=
      ⟨fun v => ok ((check v.val (recovery _ v.property)).1 v.property)⟩
    simp [ok]

end RangeKinds
