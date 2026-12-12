/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Observable garbage tags of reversible state updates -/

@[expose] public section
namespace StateTags

/-- **An initialized tag table records the auxiliary output when the incoming tag is blank.**
The physical gate permutes all state and tag pairs. Only the blank slice is observed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
finite state updates. The reversible slice model is local. Defined here. -/
def Realizes {Q H : Type*} (f : Q → Q) (blank : H) (t : Q → H) :=
  ∃ e : Equiv.Perm (Q × H),∀ q,e (q,blank)=(f q,t q)

/-- **Initialized reversible tag tables are independent injections on the target fibers.**
For finite states and a finite tag alphabet with a blank, distinct tag tables rather
than full gate permutations are counted. A fiber of size $m$ contributes the falling
factorial of the alphabet size of order $m$. A realization exists exactly when every
fiber fits in the alphabet, including states with no predecessor.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.2, deterministic transitions and runs, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
finite-state transitions. The observable-table census is local. Proved here. -/
theorem census {Q H : Type*} [Fintype Q] [Fintype H] (f : Q → Q) (b : H) :
    let F := fun y => {x : Q // f x=y}
    Nat.card {t : Q → H // Realizes f b t}=(∏ y,(Fintype.card H).descFactorial (Nat.card (F y))) ∧
      ((∃ t,Realizes f b t) ↔ ∀ y,Nat.card (F y)≤Fintype.card H) := by
  classical
  intro F; let inst (y : Q) : Fintype (F y) := Fintype.ofFinite _
  have ok (t : Q → H) : Realizes f b t ↔ ∀ y,Function.Injective (fun x : F y => t x.1) := by
    constructor
    · rintro ⟨e,eq⟩ y x z h; apply Subtype.ext
      have v : e (x.1,b)=e (z.1,b) := by rw [eq,eq]; exact Prod.ext (x.2.trans z.2.symm) h
      exact congrArg Prod.fst (e.injective v)
    · intro inj; apply Equiv.Perm.exists_extending_pair (fun x => (x,b)) (fun x => (f x,t x))
      · intro _ _ h; exact congrArg Prod.fst h
      · intro x z h; have h₁ := congrArg Prod.fst h; have h₂ := congrArg Prod.snd h
        exact congrArg Subtype.val (inj (f x) (a₁:=⟨x,rfl⟩) (a₂:=⟨z,h₁.symm⟩) h₂)
  let tab := fun (v : ∀ y,F y ↪ H) x => v (f x) ⟨x,rfl⟩
  have atFiber (v : ∀ y,F y ↪ H) y (x : F y) : tab v x.1=v y x := by rcases x with ⟨a,rfl⟩; rfl
  let e : {t : Q → H // Realizes f b t} ≃ ((y : Q) → F y ↪ H) :=
    { toFun := fun t y => ⟨fun x => t.1 x.1,(ok t.1).1 t.2 y⟩
      invFun := fun v => ⟨tab v,(ok _).2 (fun y x z h => (v y).injective
        ((atFiber v y x).symm.trans (h.trans (atFiber v y z))))⟩
      left_inv := fun _ => rfl
      right_inv := fun v => funext (fun y => Function.Embedding.ext (atFiber v y)) }
  constructor
  · rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_pi]
    simp only [Fintype.card_embedding_eq,Nat.card_eq_fintype_card]
  · constructor
    · rintro ⟨t,h⟩ y; simpa using Fintype.card_le_of_embedding (e ⟨t,h⟩ y)
    · intro h; have emb y : Nonempty (F y ↪ H) := by
        apply Function.Embedding.nonempty_of_card_le; simpa using h y
      exact ⟨_,(e.symm (fun y => (emb y).some)).2⟩

end StateTags
