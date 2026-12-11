/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Reversing heterogeneous itineraries of labeled port moves -/

@[expose] public section
namespace PortItinerary

/-- **Follow the supplied stages and collect their reverse instructions in reverse order.**
Each stage acts bijectively on vertex-port pairs. Its returned port, which need not be its
input port, is saved with the inverse stage. Different stages may describe different graphs.
Loops and multiple edges require no special cases because ports, not just endpoints, are kept.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §§16.4.1–16.4.2, path-product discussion and Lemma 16.28, pp. 297–298,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This extends the two-step path product
computation to a heterogeneous stage list. -/
def travel {V P : Type*} (v : V) : List (Equiv.Perm (V × P) × P) →
    V × List (Equiv.Perm (V × P) × P)
  | [] => (v,[])
  | (g,p)::s => let (u,q) := g (v,p); let (z,t) := travel u s; (z,t++[(g.symm,q)])

private theorem append {V P : Type*} (v : V) (a b : List (Equiv.Perm (V × P) × P)) :
    travel v (a++b) = let (u,r) := travel v a; let (z,t) := travel u b; (z,t++r) := by
  induction a generalizing v with
  | nil => simp [travel]
  | cons h a ih => obtain ⟨g,p⟩ := h; simp [travel,ih,List.append_assoc]

/-- **Running the returned itinerary restores every original stage and port.**
The reverse instructions have the same length. Starting at the forward endpoint, they
recover both the original start and the complete list of original instructions. In the
undirected case each elementary stage is an involution but the reverse list must still
reverse their order; a product of distinct stages need not be an involution.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §§16.4.1–16.4.2, path-product discussion and Lemma 16.28, pp. 297–298,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The construction in the text suggests
composing the local maps. The complete round-trip statement keeps all returned port labels and
handles arbitrary bijective stages. -/
theorem roundTrip {V P : Type*} (v : V) (s : List (Equiv.Perm (V × P) × P)) :
    (travel v s).2.length=s.length ∧ travel (travel v s).1 (travel v s).2=(v,s) := by
  induction s generalizing v with
  | nil => exact ⟨rfl,rfl⟩
  | cons h s ih =>
    obtain ⟨g,p⟩ := h; cases e : g (v,p) with | mk u q =>
      obtain ⟨len,back⟩ := ih u
      have undo : g.symm (u,q)=(v,p) := g.symm_apply_eq.mpr e.symm
      simp [travel,e,append,len,back,undo]

/-- **Two-stage forward and reversed products have equal endpoint multiplicities.**
Choose each outgoing port independently from the finite port alphabet at each of two
stages. A port pair connecting $v$ to $u$ corresponds bijectively to a port pair returning
from $u$ to $v$ under the inverse stages in opposite order. Thus parallel edges contribute
their full multiplicity. No commutativity or spectral property of the two graphs is assumed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §§16.4.1–16.4.2, path-product discussion and Lemma 16.28, pp. 297–298,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The path product gives the forward
endpoint. Its reversed fiber count is proved here. -/
theorem counts {V P : Type*} [DecidableEq V] [Fintype P] (g h : Equiv.Perm (V × P)) (v u : V) :
    let endpoint := fun (a b : Equiv.Perm (V × P)) (x : V) (p : P × P) =>
      (b ((a (x,p.1)).1,p.2)).1
    Fintype.card {p : P × P // endpoint g h v p=u} =
      Fintype.card {q : P × P // endpoint h.symm g.symm u q=v} := by
  intro endpoint
  let rev := fun (a b : Equiv.Perm (V × P)) (x : V) (p : P × P) =>
    ((b ((a (x,p.1)).1,p.2)).2,(a (x,p.1)).2)
  have back (a b : Equiv.Perm (V × P)) (x : V) (p : P × P) :
      endpoint b.symm a.symm (endpoint a b x p) (rev a b x p)=x ∧
      rev b.symm a.symm (endpoint a b x p) (rev a b x p)=p := by simp [endpoint,rev]
  apply Fintype.card_congr; exact {
    toFun := fun p => ⟨rev g h v p.val,by simpa only [p.property] using (back g h v p.val).1⟩
    invFun := fun q => ⟨rev h.symm g.symm u q.val,by
      simpa only [q.property,Equiv.symm_symm] using (back h.symm g.symm u q.val).1⟩
    left_inv := fun p => Subtype.ext (by simpa only [p.property] using (back g h v p.val).2)
    right_inv := fun q => Subtype.ext (by
      simpa only [q.property,Equiv.symm_symm] using (back h.symm g.symm u q.val).2) }

end PortItinerary
