/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Arbitrary prefix conflicts at a partially specified Boolean cut -/

@[expose] public section
namespace CutConflict
open Finset

/-- **A suffix naming an oriented edge asks which endpoint was in the prefix.**
For that suffix only the first endpoint (false) and the second endpoint (true) are
specified. Nonedges impose no conditions. The decoder uses only the saved state and
the presented suffix, not the prefix itself.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean input tables, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives Boolean input tables.
The sparse cut construction is local. Defined here. -/
def Fits {I M : Type*} (E : I → I → Prop) (send : I → M) (out : M × (I × I) → Bool) :=
  ∀ a b,E a b → out (send a,a,b)=false ∧ out (send b,a,b)=true

open scoped Classical in
/-- **Two promised rows per edge column realize graph coloring as exact cut-memory feasibility.**
For a graph on finitely many vertices, an encoder works exactly when adjacent vertices have
different named states. Hence
all graph coloring obstructions occur, not just different residual rows of a total
function. For each viable encoder every unobserved state-column cell is one free bit;
the decoder count includes unused states and all the unconstrained nonedge columns.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §6.1, Boolean input tables, pp. 101–102,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies finite Boolean
decisions. The realization and decoder count are local. Proved here. -/
theorem realization {I : Type*} [Fintype I] (E : I → I → Prop) (m : Nat) :
    let proper := fun s : I → Fin m => ∀ a b,E a b → s a ≠ s b
    (∀ s,(∃ d,Fits E s d) ↔ proper s) ∧
      ∀ s : I → Fin m,
        let blank := univ.filter (fun x : Fin m × (I × I) =>
          ¬(E x.2.1 x.2.2 ∧ (x.1=s x.2.1 ∨ x.1=s x.2.2)))
        (univ.filter (fun d => Fits E s d)).card=if proper s then 2^blank.card else 0 := by
  classical
  intro proper
  have feasible (s : I → Fin m) : (∃ d,Fits E s d) ↔ proper s := by
    constructor
    · rintro ⟨d,ok⟩ a b edge same; obtain ⟨l,r⟩ := ok a b edge; rw [same,r] at l; cases l
    · intro h; refine ⟨fun x => decide (x.1=s x.2.2),?_⟩; intro a b edge; simp [h a b edge]
  refine ⟨feasible,?_⟩; intro s B
  let C := univ.filter (fun d => Fits E s d)
  split_ifs with ok
  · let restrict (d : C) := fun x : B => d.val x.val
    have bij : Function.Bijective restrict := by
      constructor
      · intro d f e; apply Subtype.ext; funext x
        by_cases free : x ∈ B
        · exact congrFun e ⟨x,free⟩
        · have forced : E x.2.1 x.2.2 ∧ (x.1=s x.2.1 ∨ x.1=s x.2.2) := by
            by_contra deny; exact free (mem_filter.mpr ⟨mem_univ _,deny⟩)
          obtain ⟨a,b⟩ := (mem_filter.mp d.property).2 _ _ forced.1
          obtain ⟨c,g⟩ := (mem_filter.mp f.property).2 _ _ forced.1
          rcases x with ⟨j,x,y⟩; rcases forced.2 with h|h <;> dsimp only at h ⊢ <;> subst j
          · exact a.trans c.symm
          · exact b.trans g.symm
      · intro t
        let out := fun x => if h : x ∈ B then t ⟨x,h⟩ else decide (x.1=s x.2.2)
        have h : Fits E s out := by
          intro a b ab; have l : (s a,a,b) ∉ B := by simp [B,ab]
          have r : (s b,a,b) ∉ B := by simp [B,ab]
          simp [out,l,r,ok _ _ ab]
        refine ⟨⟨out,mem_filter.mpr ⟨mem_univ _,h⟩⟩,?_⟩; funext x; simp [restrict,out,x.property]
    have h := Fintype.card_congr (Equiv.ofBijective restrict bij)
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool] using h
  · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro d dm; exact ok ((feasible s).1 ⟨d,(mem_filter.mp dm).2⟩)

end CutConflict
