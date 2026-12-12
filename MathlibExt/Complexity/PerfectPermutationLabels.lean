/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **Perfect labelings are exactly the cycle-consistent root labels.**
On a finite connected constraint graph choose a root, a finite label alphabet, and one
bijection per oriented edge mapping the tail label to the head label. For each vertex
choose a transport permutation from the root, identity at the root. Assume the edges on
which these transports agree identically connect every vertex to the root (for example,
use transports along a spanning tree). Then evaluation at the root bijects the perfect
labelings with the labels fixed by every edge residual: transport to its tail, traverse
its bijection, and transport back from its head. Counting those labels gives the exact
number of perfect solutions, including zero; the graph may have loops or parallel edges.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 7.27, p. 200, defines bijective constraints and asks for a
polynomial-time exact-satisfiability algorithm. The root-transport consistency equivalence and
count of perfect labelings on the stated connected graph are proved here. -/
theorem perfect_permutation_labels {V E L : Type*} [Fintype V] [Fintype E] [Fintype L]
    (u v : E → V) (π : E → Equiv.Perm L) (r : V) (T : V → Equiv.Perm L) (root : T r = Equiv.refl L)
    (connected : ∀ x, ∀ H : V → Prop, H r →
      (∀ e, (T (u e)).trans (π e)=T (v e) → (H (u e) ↔ H (v e))) → H x) :
    let good := fun a : V → L => ∀ e, π e (a (u e))=a (v e)
    let ok := fun t : L => ∀ e, (T (v e)).symm (π e (T (u e) t))=t
    (∀ a, good a ↔ (ok (a r) ∧ ∀ x, a x=T x (a r))) ∧
      (univ.filter good).card = (univ.filter ok).card := by
  classical
  intro good ok
  have reconstruct a (g : good a) x : a x=T x (a r) := by
    apply connected x (fun y => a y=T y (a r)) (by simp [root]); intro e h
    have step : π e (T (u e) (a r))=T (v e) (a r) := congrArg (fun z : Equiv.Perm L => z (a r)) h
    exact ⟨fun left => by rw [← g e,left,step],
      fun right => (π e).injective (by rw [g e,right,step])⟩
  have characterization a : good a ↔ (ok (a r) ∧ ∀ x, a x=T x (a r)) := by
    constructor
    · intro h; refine ⟨fun e => ?_,reconstruct a h⟩
      rw [← reconstruct a h (u e),h e,reconstruct a h (v e)]; simp
    · rintro ⟨h,eq⟩ e; rw [eq (u e),eq (v e)]; exact (T (v e)).symm_apply_eq.mp (h e)
  refine ⟨characterization,?_⟩
  apply card_bij' (fun a _ => a r) (fun t _ x => T x t)
  · intro a ha; exact mem_filter.mpr ⟨mem_univ _,((characterization a).mp (mem_filter.mp ha).2).1⟩
  · intro t ht; apply mem_filter.mpr; refine ⟨mem_univ _,fun e => ?_⟩
    exact (T (v e)).symm_apply_eq.mp ((mem_filter.mp ht).2 e)
  · intro a ha; exact funext (fun x => (reconstruct a (mem_filter.mp ha).2 x).symm)
  · intro t _; simp [root]

end MathlibExt.Complexity
