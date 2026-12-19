/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Metric
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Nearest tandem repeats in unit edit distance -/

@[expose] public section
namespace Cslib.Algorithms.Lean.SquareEdit
open Finset

/-- **Split bill.** For a word $w$ and $k\in\mathbb{N}$, the split bill is the unit-cost edit
distance computed by `editDistance` from the first $k$ letters of $w$ (all of $w$ when $k\ge|w|$)
to the remaining letters. When the equality test on letters agrees with equality, this is the
least number of insertions, deletions and substitutions turning the first part into the second,
a kept matching symbol costing nothing.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words, length and concatenation, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
word length and concatenation. Defined here. -/
def splitBill {A : Type*} [BEq A] (w : List A) (k : Nat) :=
  (editDistance (w.take k) (w.drop k)).ret.distance

/-- **A cheapest split supplies a nearest square, even among squares of unbounded length.**
Cut a word at any least-bill boundary and duplicate its prefix. The distance to this
square equals the split bill, and no doubled word is nearer. Empty halves and the empty
word are included. The alignment need not preserve the middle of the original word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§§1.1–1.2, words, length and concatenation, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
concatenation. Proved here. -/
theorem nearest {A : Type*} [BEq A] [LawfulBEq A] (w : List A) :
    (∃ k≤w.length,∀ i≤w.length,splitBill w k≤splitBill w i) ∧
    ∀ k≤w.length,(∀ i≤w.length,splitBill w k≤splitBill w i) →
      (editDistance w (w.take k++w.take k)).ret.distance=splitBill w k ∧
      ∀ v : List A,splitBill w k≤(editDistance w (v++v)).ret.distance := by
  let lhs : EditStep A → Option A
    | .keep a | .delete a | .substitute a _ => some a | .insert _ => none
  let rhs : EditStep A → Option A
    | .keep a | .insert a | .substitute _ a => some a | .delete _ => none
  have script (p : EditScript A) (u z : List A) : p.Transforms u z ↔
      u=p.filterMap lhs ∧ z=p.filterMap rhs := by
    unfold EditScript.Transforms; induction p generalizing u z with
    | nil => cases u <;> simp [EditScript.apply?]
    | cons a p ih =>
      cases a with
      | delete a => cases u with
        | nil => simp [EditScript.apply?,lhs]
        | cons c u => by_cases eq : a=c <;> simp [EditScript.apply?,lhs,rhs,eq,ih]; grind
      | keep a => cases u with
        | nil => simp [EditScript.apply?,lhs]
        | cons c u => by_cases eq : a=c <;>
            simp [EditScript.apply?,lhs,rhs,eq,ih,Option.map_eq_some_iff] <;> grind
      | substitute a b => cases u with
        | nil => simp [EditScript.apply?,lhs]
        | cons c u => by_cases eq : a=c <;>
            simp [EditScript.apply?,lhs,rhs,eq,ih,Option.map_eq_some_iff] <;> grind
      | insert a => simp [EditScript.apply?,lhs,rhs,ih,Option.map_eq_some_iff]; grind
  have cut (p : EditScript A) (a b : List A) (eq : p.filterMap rhs=a++b) :
      ∃ s t,p=s++t ∧ s.filterMap rhs=a ∧ t.filterMap rhs=b := by
    induction p generalizing a b with
    | nil => have both : a=[] ∧ b=[] := List.append_eq_nil_iff.mp eq.symm
             exact ⟨[],[],rfl,both.1.symm,both.2.symm⟩
    | cons c p ih =>
      cases a with
      | nil => exact ⟨[],c::p,rfl,rfl,eq⟩
      | cons x a => cases val : rhs c with
        | none => simp only [List.filterMap_cons_none val] at eq
                  obtain ⟨s,t,h,ha,hb⟩ := ih (x::a) b eq
                  exact ⟨c::s,t,by simp [h],by simp [val,ha],hb⟩
        | some y =>
          have both : y=x ∧ p.filterMap rhs=a++b := by simpa [val] using eq
          obtain ⟨s,t,h,ha,hb⟩ := ih a b both.2
          exact ⟨c::s,t,by simp [h],by simp [val,ha,both.1],hb⟩
  have upper (k : Nat) : (editDistance w (w.take k++w.take k)).ret.distance≤splitBill w k := by
    let u := w.take k; let v := w.drop k
    have one := editDistance_script_applies u u; have two := editDistance_script_applies v u
    have applyBoth := one.append two; rw [show u++v=w from List.take_append_drop ..] at applyBoth
    have bound := editDistance_minimal _ _ _ applyBoth
    simpa [EditScript.cost_append,editDistance_script_cost,editDistance_self,splitBill,u,v,
      editDistance_comm (w.drop k) (w.take k)] using bound
  obtain ⟨k,km,low⟩ := exists_min_image (range (w.length+1)) (splitBill w) (by simp)
  refine ⟨⟨k,by simpa using mem_range.mp km,fun i hi => low _ (mem_range.mpr (by omega))⟩,?_⟩
  intro j _ best
  have lower (v : List A) : splitBill w j≤(editDistance w (v++v)).ret.distance := by
    let p := (editDistance w (v++v)).ret.script
    obtain ⟨src,out⟩ := (script p w (v++v)).1 (editDistance_script_applies ..)
    obtain ⟨s,t,eq,first,last⟩ := cut p v v out.symm
    let u := s.filterMap lhs; let z := t.filterMap lhs
    have joined : w=u++z := by rw [src,eq,List.filterMap_append]
    have h := best u.length (by rw [joined]; simp)
    have ss := editDistance_minimal u v s ((script ..).2 ⟨rfl,first.symm⟩)
    have tt := editDistance_minimal z v t ((script ..).2 ⟨rfl,last.symm⟩)
    have tri := editDistance_triangle u v z; rw [editDistance_comm v z] at tri
    have cost := editDistance_script_cost w (v++v); change p.cost=_ at cost
    rw [eq,EditScript.cost_append] at cost
    have hcut : splitBill w u.length=(editDistance u z).ret.distance := by
      unfold splitBill; rw [joined,List.take_left,List.drop_left]
    rw [hcut] at h; exact h.trans (tri.trans (by omega))
  exact ⟨le_antisymm (upper j) (lower _),lower⟩

end Cslib.Algorithms.Lean.SquareEdit
