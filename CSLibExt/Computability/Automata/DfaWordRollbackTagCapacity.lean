/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Side information needed to undo a known deterministic word action -/

@[expose] public section
namespace RunBackup
open Finset

/-- **A rollback tag distinguishes allowed starts that have the same final state.**
The word is known to the decoder. Starts outside the given finite set impose no constraints,
and tags may be reused at different endpoints.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
extended deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
deterministic evaluation of words. Defined here. -/
def Safe {A Q : Type*} (M : DFA A Q) (w : List A) (S : Finset Q) {k : Nat} (tag : S → Fin k) :=
  ∀ x y : S,M.evalFrom x.val w=M.evalFrom y.val w → tag x=tag y → x=y

/-- **The endpoint fibers give both the exact rollback capacity and the number of valid encodings.**
On a finite state type, the least possible number of tags is the largest fiber size of
the word action restricted to allowed starts, or zero for an empty family. For $k$ tags
the number of encodings is the product of the falling factorials of $k$ at those sizes.
Decoders may return none on impossible inputs; arbitrary decoder choices there are not counted.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
extended deterministic transitions, pp. 3–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
specifies DFA word actions. Proved here. -/
theorem capacity {A Q : Type*} [Fintype Q] [DecidableEq Q] (M : DFA A Q) (w : List A)
    (S : Finset Q) (k : Nat) :
    let endAt := fun x : S => M.evalFrom x.val w
    let n := fun q => Fintype.card {x : S // endAt x=q}
    (∀ tag : S → Fin k, Safe M w S tag ↔ ∃ d : Q → Fin k → Option S,
      ∀ x,d (endAt x) (tag x)=some x) ∧
    (Nat.card {tag : S → Fin k // Safe M w S tag}=∏ q : Q,k.descFactorial (n q)) ∧
    ((∃ tag : S → Fin k,Safe M w S tag) ↔ univ.sup n≤k) := by
  classical
  intro endAt n; let F (q : Q) := {x : S // endAt x=q}
  let Tags := {tag : S → Fin k // Safe M w S tag}
  have dec (tag : S → Fin k) : Safe M w S tag ↔
      ∃ d : Q → Fin k → Option S,∀ x,d (endAt x) (tag x)=some x := by
    constructor
    · intro h
      refine ⟨fun q t => if ex : ∃ x : S,endAt x=q ∧ tag x=t then some ex.choose else none,?_⟩
      intro x; let e : ∃ y : S,endAt y=endAt x ∧ tag y=tag x := ⟨x,rfl,rfl⟩
      simp only [dite_eq_left e,Option.some.injEq]; exact h _ _ e.choose_spec.1 e.choose_spec.2
    · rintro ⟨d,ok⟩ x y same eq; change endAt x=endAt y at same
      have a := ok x; rw [same,eq,ok y] at a; exact (Option.some.inj a).symm
  let iso : Tags ≃ ((q : Q) → F q ↪ Fin k) := {
    toFun := fun f q => ⟨fun x => f.val x.val,by
      intro a b h; apply Subtype.ext; exact f.property _ _ (a.property.trans b.property.symm) h⟩
    invFun := fun g => ⟨fun x => g (endAt x) ⟨x,rfl⟩,by
      intro x y ex same; change endAt x=endAt y at ex
      have transfer (i j : Q) (eq : i=j) (a : F i) (b : F j) (v : g i a=g j b) : a.val=b.val := by
        subst j; exact congrArg Subtype.val ((g i).injective v)
      exact transfer _ _ ex ⟨x,rfl⟩ ⟨y,rfl⟩ same⟩
    left_inv := fun _ => rfl
    right_inv := by intro g; funext q; ext ⟨x,e⟩; subst q; rfl }
  have count : Nat.card Tags=∏ q : Q,k.descFactorial (n q) := by
    rw [Nat.card_congr iso,Nat.card_pi]; apply prod_congr rfl; intro q _
    rw [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin]
  refine ⟨dec,count,?_⟩; constructor
  · rintro ⟨f,ok⟩; apply Finset.sup_le; intro q _
    simpa [F,n] using Fintype.card_le_of_injective _ (iso ⟨f,ok⟩ q).injective
  · intro bound
    have room (q : Q) : Fintype.card (F q)≤Fintype.card (Fin k) := by
      simp only [Fintype.card_fin]; exact (le_sup (f:=n) (mem_univ q)).trans bound
    let g (q : Q) := (Function.Embedding.nonempty_of_card_le (room q)).some
    exact ⟨(iso.symm g).val,(iso.symm g).property⟩

end RunBackup
