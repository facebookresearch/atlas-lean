/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Inverting terminal turn inventories of binary parses -/

@[expose] public section
namespace TurnFlow
open Multiset

/-- **An address type counts the left and right turns on a root-to-leaf path.**
Addresses are stored with the latest turn first; false means left.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered parse branches. The address type is local. Defined here. -/
def turns (p : List Bool) : Nat × Nat := (p.count false,p.count true)

/-- **Each used fork supplies one slot of each successor type.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary forks. The two-coordinate supply is local. Defined here. -/
def kids (F : Multiset (Nat × Nat)) := F.map (fun p => (p.1+1,p.2)) + F.map (fun p => (p.1,p.2+1))

/-- **A parse frontier grows by replacing one actual address with its two ordered children.**
The middle multiset records the type of each fork expanded during construction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse shapes. The inventory growth relation is local. Defined here. -/
inductive Grow : Multiset (List Bool) → Multiset (Nat × Nat) → Multiset (List Bool) → Prop
  | stop (S) : Grow S 0 S
  | fork (p S) {F V} : Grow ((false::p)::ₘ(true::p)::ₘS) F V → Grow (p::ₘS) (turns p::ₘF) V

private theorem forked (p : Nat × Nat) (F : Multiset (Nat × Nat)) :
    kids (p::ₘF)=(p.1+1,p.2)::ₘ(p.1,p.2+1)::ₘkids F := by
  simp only [kids,Multiset.map_cons,cons_add,add_cons]; simp only [cons_swap]

private theorem plain (p : List Bool) : turns (false::p)=((turns p).1+1,(turns p).2) ∧
    turns (true::p)=((turns p).1,(turns p).2+1) := by simp [turns]

/-- **Slot conservation is necessary and sufficient and fixes every internal type multiplicity.**
Start with the prescribed frontier, for example the single empty address at a root.
All slots supplied initially or by forks must be consumed by a fork or a terminal.
A fork of least remaining total depth cannot depend on another remaining fork, so
sufficient supply can be turned into an actual schedule. The inferred fork inventory
is unique even when many ordered parse frontiers have the same leaf types.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered binary parses. The inverse feasibility test is local. Proved here. -/
theorem invert (S : Multiset (List Bool)) (L F : Multiset (Nat × Nat)) :
    ((∃ V,Grow S F V ∧ V.map turns=L) ↔ S.map turns+kids F=L+F) ∧
      ∀ G,S.map turns+kids F=L+F → S.map turns+kids G=L+G → F=G := by
  have forward {U T V} (h : Grow U T V) : U.map turns+kids T=V.map turns+T := by
    induction h with
    | stop => simp [kids]
    | fork p U h ih =>
      simp only [Multiset.map_cons,(plain p).1,(plain p).2,cons_add] at ih
      simp only [Multiset.map_cons,forked,cons_add,add_cons]; rw [←ih]; simp only [cons_swap]
  let depth := fun p : Nat × Nat => p.1+p.2
  have noneBefore {D : Multiset (Nat × Nat)} {p} (min' : ∀ q ∈ D,depth p ≤ depth q) :
      p ∉ kids D := by
    rintro h; rcases Multiset.mem_add.mp h with a|a <;>
      obtain ⟨⟨i,j⟩,m,rfl⟩ := Multiset.mem_map.mp a
    all_goals have q := min' _ m; dsimp [depth] at q; omega
  have construct (k) (U : Multiset (List Bool)) (D : Multiset (Nat × Nat)) (sz : D.card=k)
      (eq : U.map turns+kids D=L+D) : ∃ V,Grow U D V ∧ V.map turns=L := by
    induction k generalizing U D with
    | zero => obtain rfl := Multiset.card_eq_zero.mp sz; exact ⟨U,.stop _,by simpa [kids] using eq⟩
    | succ k ih =>
      have ne : D.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr (fun z => by simp [z] at sz)
      obtain ⟨p,pm,min'⟩ := Finset.exists_min_image D.toFinset depth ne
      have m : p ∈ D := Multiset.mem_toFinset.mp pm
      have no := noneBefore (D:=D) (p:=p) (by simpa using min')
      have supplied : p ∈ U.map turns := by
        have h : p ∈ L+D := Multiset.mem_add.mpr (Or.inr m); rw [←eq] at h
        exact (Multiset.mem_add.mp h).resolve_right no
      obtain ⟨a,am,pa⟩ := Multiset.mem_map.mp supplied; subst p
      let U' := U.erase a; let D' := D.erase (turns a)
      have old : a::ₘU'=U := cons_erase am; have root : turns a::ₘD'=D := cons_erase m
      have e : (((false::a)::ₘ(true::a)::ₘU').map turns)+kids D'=L+D' := by
        rw [←old,←root] at eq; simp only [Multiset.map_cons,forked,cons_add,add_cons] at eq
        apply (cons_inj_right (turns a)).mp
        simpa only [Multiset.map_cons,(plain a).1,(plain a).2,cons_add,cons_swap] using eq
      obtain ⟨V,build,l⟩ := ih _ _ (by dsimp [D']; rw [card_erase_of_mem m,sz]; rfl) e
      exact ⟨V,old ▸ root ▸ Grow.fork a U' build,l⟩
  have left (D : Multiset (Nat × Nat)) (a b) :
      (D.map (fun p => (p.1+1,p.2))).count (a,b)=match a with | 0 => 0 | k+1 => D.count (k,b) := by
    induction D using Multiset.induction_on with
    | empty => cases a <;> simp
    | cons p D ih => rcases p with ⟨u,v⟩; cases a <;> simp [Multiset.count_cons,ih,Prod.ext_iff]
  have right (D : Multiset (Nat × Nat)) (a b) :
      (D.map (fun p => (p.1,p.2+1))).count (a,b)=match b with | 0 => 0 | k+1 => D.count (a,k) := by
    induction D using Multiset.induction_on with
    | empty => cases b <;> simp
    | cons p D ih => rcases p with ⟨u,v⟩; cases b <;> simp [Multiset.count_cons,ih,Prod.ext_iff]
  refine ⟨⟨fun ⟨V,h,e⟩ => e ▸ forward h,construct _ _ _ rfl⟩,?_⟩; intro G ef eg
  have agree (k a b : Nat) (h : a+b=k) : F.count (a,b)=G.count (a,b) := by
    induction k using Nat.strong_induction_on generalizing a b with | ind k ih =>
      have f := congrArg (Multiset.count (a,b)) ef; have g := congrArg (Multiset.count (a,b)) eg
      simp only [kids,count_add,left,right] at f g
      cases a with
      | zero => cases b with
        | zero => dsimp only at f g; omega
        | succ b => have h := ih b (by omega) 0 b (by omega); dsimp only at f g; omega
      | succ a => cases b with
        | zero => have h := ih a (by omega) a 0 (by omega); dsimp only at f g; omega
        | succ b => have h1 := ih (a+(b+1)) (by omega) a (b+1) rfl
                    have h2 := ih (a+1+b) (by omega) (a+1) b rfl; dsimp only at f g; omega
  exact Multiset.ext.mpr (fun ⟨a,b⟩ => agree _ a b rfl)

end TurnFlow
