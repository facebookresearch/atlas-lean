/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import Mathlib.Logic.Relation

/-! # Connected and strongly connected place/transition nets -/

@[expose] public section

namespace Cslib.PlaceTransitionNet

/-- Every pair of nodes is joined by a path that may traverse arcs in either direction. -/
def IsConnected {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) : Prop :=
  ∀ x y : P ⊕ T,
    Relation.ReflTransGen (Relation.SymmGen (fun a b => 0 < N.weight a b)) x y

/-- Every pair of nodes is joined by a directed path of arcs, possibly of length zero. -/
def IsStronglyConnected {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) : Prop :=
  ∀ x y : P ⊕ T, Relation.ReflTransGen (fun a b => 0 < N.weight a b) x y

/-- Every strongly connected net is connected. -/
theorem IsStronglyConnected.isConnected {P T : Type*} [Fintype P] [Fintype T]
    {N : PlaceTransitionNet P T} (h : N.IsStronglyConnected) : N.IsConnected := by
  intro x y
  exact Relation.ReflTransGen.mono (fun _ _ hxy => Relation.SymmGen.of_rel hxy) x y (h x y)

/-- A subsingleton net is strongly connected. Its `nonempty` field ensures a single node. -/
theorem isStronglyConnected_of_subsingleton {P T : Type*} [Fintype P] [Fintype T]
    [Subsingleton (P ⊕ T)] (N : PlaceTransitionNet P T) : N.IsStronglyConnected := by
  intro x y
  cases Subsingleton.elim x y
  exact Relation.ReflTransGen.refl

/-- **Connected and strongly connected nets.** A connected net is strongly connected if and
only if every arc has a directed return path. Arcs are exactly the positive-weight pairs on
`P ⊕ T`. The net is finite and nonempty by `PlaceTransitionNet`; neither sort individually
has to be inhabited, allowing the single-node case. Esparza's narrower convention for marked
Petri nets additionally requires connectedness and an inhabited place and transition sort;
those restrictions are not needed for this structural characterization.

J. Esparza, *Petri Nets*, lecture notes, version of 18 June 2019, §1.2, p. 14,
Proposition 1.2.4(2) and the preceding definitions and remarks; Definition 1.3.8, p. 16.
https://archive.model.in.tum.de/um/courses/petri/SS2019/PNSkript.pdf -/
theorem isStronglyConnected_iff_arc_return {P T : Type*} [Fintype P] [Fintype T]
    (N : PlaceTransitionNet P T) (hconnected : N.IsConnected) :
    N.IsStronglyConnected ↔ ∀ x y : P ⊕ T, 0 < N.weight x y →
      Relation.ReflTransGen (fun a b => 0 < N.weight a b) y x := by
  constructor
  · intro h x y _
    exact h y x
  · intro hreturn x y
    induction hconnected x y with
    | refl => exact Relation.ReflTransGen.refl
    | tail hxy hyz ih =>
      rcases hyz with hyz | hzy
      · exact ih.tail hyz
      · exact ih.trans (hreturn _ _ hzy)

end Cslib.PlaceTransitionNet
