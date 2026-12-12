/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Exact support of a reversible input alphabet -/

@[expose] public section
namespace PermMenu
open Finset
variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- **The visible transition menu is the union of the directed edges of all letters.**
Empty alphabets have empty menus. Different letters may have the same state action.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, transitions of finite automata, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies state transitions. The reversible alphabet menu is local. Defined here. -/
def menu {A : Type*} [Fintype A] (f : A → Equiv.Perm Q) : Finset (Q × Q) :=
  univ.biUnion (fun a => univ.image (fun q => (q,f a q)))

open scoped Classical in
/-- **The exact alphabet count subtracts the counts of all proper transition submenus.**
Letters are named and each is a permutation. Raising the number of supported
permutations to the alphabet size counts alphabets using only allowed edges. Grouping
these by their actual union gives the subtraction rule, starting at the empty menu.
With no size prescribed, realization is possible exactly when each requested edge
lies in a supported permutation; one letter per edge then suffices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, transitions of finite automata, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text provides
finite automata. The support criterion and census are local. Proved here. -/
theorem census (R : Finset (Q × Q)) (k : Nat) :
    let supported := fun (p : Equiv.Perm Q) => ∀ i,(i,p i) ∈ R
    let E := univ.filter supported
    let exactCount := fun T => (univ.filter (fun f : Fin k → Equiv.Perm Q => menu f=T)).card
    exactCount R=E.card^k-∑ T ∈ R.powerset.erase R,exactCount T ∧
      ((∃ n,∃ f : Fin n → Equiv.Perm Q,menu f=R) ↔
        ∀ e ∈ R,∃ p : Equiv.Perm Q,supported p ∧ p e.1=e.2) ∧
      ((∃ f : Fin R.card → Equiv.Perm Q,menu f=R) ↔ ∀ e ∈ R,∃ p ∈ E,p e.1=e.2) := by
  classical
  intro supported E exactCount
  have edge {A : Type} [Fintype A] {f : A → Equiv.Perm Q} {e : Q × Q} :
      e ∈ menu f ↔ ∃ a,f a e.1=e.2 := by
    rcases e with ⟨i,j⟩; simp [menu]
  let L := univ.filter (fun f : Fin k → Equiv.Perm Q => menu f ⊆ R)
  have member f : f ∈ L ↔ ∀ a,f a ∈ E := by
    simp only [L,E,mem_filter,mem_univ,true_and]; constructor
    · intro sub a i; exact sub ((edge (f:=f) (e:=(i,f a i))).mpr ⟨a,rfl⟩)
    · intro all' e m; obtain ⟨a,eq⟩ := (edge (f:=f)).mp m
      simpa only [eq,Prod.mk.eta] using all' a e.1
  let lift (f : Fin k → E) : L := ⟨fun a => (f a).val,(member _).2 (fun a => (f a).property)⟩
  have bij : Function.Bijective lift := by
    constructor
    · intro f g eq; funext a; exact Subtype.ext (congrFun (congrArg Subtype.val eq) a)
    · rintro ⟨f,m⟩; exact ⟨fun a => ⟨f a,(member f).1 m a⟩,rfl⟩
  have sized : L.card=E.card^k := by
    simpa using (Fintype.card_congr (Equiv.ofBijective lift bij)).symm
  have partition := @card_eq_sum_card_fiberwise _ _ _ (fun f : Fin k → Equiv.Perm Q => menu f) L
    R.powerset (fun f m => mem_powerset.mpr (mem_filter.mp m).2)
  have group T (m : T ∈ R.powerset) : (L.filter (fun f => menu f=T)).card=exactCount T := by
    apply congrArg Finset.card; ext f; simp only [L,mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (fun e => e ▸ mem_powerset.mp m)
  rw [sum_congr rfl group,←sum_erase_add _ _ (show R ∈ R.powerset by simp),sized] at partition
  have covered {A : Type} [Fintype A] (f : A → Equiv.Perm Q) (eq : menu f=R) :
      ∀ e ∈ R,∃ p : Equiv.Perm Q,supported p ∧ p e.1=e.2 := by
    intro e em; obtain ⟨a,h⟩ := (edge (f:=f)).mp (eq ▸ em : e ∈ menu f)
    exact ⟨f a,fun i => eq ▸ (edge (f:=f) (e:=(i,f a i))).mpr ⟨a,rfl⟩,h⟩
  have make (h : ∀ e ∈ R,∃ p : Equiv.Perm Q,supported p ∧ p e.1=e.2) :
      ∃ f : Fin R.card → Equiv.Perm Q,menu f=R := by
    choose p inR hits using h; let ix := Fintype.equivFinOfCardEq (Fintype.card_coe R)
    let f (a : Fin R.card) := p (ix.symm a).val (ix.symm a).property
    refine ⟨f,?_⟩; ext e; rw [edge]; constructor
    · rintro ⟨a,eq⟩; have ok := inR (ix.symm a).val (ix.symm a).property e.1
      change (e.1,f a e.1) ∈ R at ok; rwa [eq,Prod.mk.eta] at ok
    · intro m; refine ⟨ix ⟨e,m⟩,?_⟩; simpa [f] using hits e m
  change E.card^k=(∑ T ∈ R.powerset.erase R,exactCount T)+exactCount R at partition
  refine ⟨by omega,⟨fun ⟨_,f,eq⟩ => covered f eq,fun h => ⟨_,make h⟩⟩,?_⟩
  simp only [E,mem_filter,mem_univ,true_and]; exact ⟨fun ⟨f,e⟩ => covered f e,make⟩

end PermMenu
