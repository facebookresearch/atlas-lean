/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HomotopyGroupBasedHomotopy

/-!
# Tests for based homotopies and maps of homotopy groups

These examples identify the map on path components induced by a map based homotopic to the identity,
build the group isomorphism on second homotopy groups induced by a based homotopy equivalence, and
transfer triviality of a homotopy group along one.
-/

@[expose] public section

open scoped Topology

namespace MathlibExtTest.Topology.Homotopy.HomotopyGroupBasedHomotopy

-- A map based homotopic to the identity fixes every path component.
example {X : Type*} [TopologicalSpace X] (f : C(X, X)) (x : X) (hx : f x = x)
    (h : f.HomotopicRel (ContinuousMap.id X) {x}) :
    HomotopyGroup.mapOfEq (N := Fin 0) f hx = id :=
  (HomotopyGroup.mapOfEq_eq_of_homotopicRel h hx rfl).trans HomotopyGroup.mapOfEq_id

-- A based homotopy equivalence induces a group isomorphism on second homotopy groups.
noncomputable example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (g : C(Y, X)) (x : X) (hg : g (f x) = x)
    (hgf : (g.comp f).HomotopicRel (ContinuousMap.id X) {x})
    (hfg : (f.comp g).HomotopicRel (ContinuousMap.id Y) {f x}) : π_ 2 X x ≃* π_ 2 Y (f x) :=
  MulEquiv.ofBijective _
    (HomotopyGroup.mapOfEqMonoidHom_pi_bijective_of_homotopicRel 1 rfl hg hgf hfg)

-- Triviality of a homotopy group transfers along a based homotopy equivalence.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (g : C(Y, X))
    (x : X) (hg : g (f x) = x) (hgf : (g.comp f).HomotopicRel (ContinuousMap.id X) {x})
    (hfg : (f.comp g).HomotopicRel (ContinuousMap.id Y) {f x}) [Subsingleton (π_ 3 Y (f x))] :
    Subsingleton (π_ 3 X x) :=
  (HomotopyGroup.mapOfEq_bijective_of_homotopicRel rfl hg hgf hfg).injective.subsingleton

end MathlibExtTest.Topology.Homotopy.HomotopyGroupBasedHomotopy
