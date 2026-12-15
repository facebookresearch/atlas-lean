/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HomotopyGroupPi

/-!
# Tests for homotopy groups of a product

These examples build the group isomorphism between the second homotopy group of a product and the
product of the second homotopy groups, use the bijection for the set of path components and for a
cube indexed by an infinite type, and deduce that a product of spaces with trivial homotopy groups
has trivial homotopy groups.
-/

@[expose] public section

open scoped Topology

namespace MathlibExtTest.Topology.Homotopy.HomotopyGroupPi

-- The second homotopy group of a product is the product of the second homotopy groups.
noncomputable example {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (x : ∀ i, X i) : π_ 2 (∀ i, X i) x ≃* ∀ i, π_ 2 (X i) (x i) :=
  MulEquiv.ofBijective _ (HomotopyGroup.pi_mapOfEqMonoidHom_eval_bijective 1)

-- The bijection also holds in degree zero, for the set of path components.
example {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i) :
    Function.Bijective fun (a : π_ 0 (∀ i, X i) x) (i : ι) ↦
      HomotopyGroup.mapOfEq (ContinuousMap.eval i) rfl a :=
  HomotopyGroup.pi_mapOfEq_eval_bijective

-- It holds for cubes indexed by an infinite type.
example {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i) :
    Function.Bijective fun (a : HomotopyGroup ℕ (∀ i, X i) x) (i : ι) ↦
      HomotopyGroup.mapOfEq (ContinuousMap.eval i) rfl a :=
  HomotopyGroup.pi_mapOfEq_eval_bijective

-- A product of spaces whose third homotopy groups are trivial has trivial third homotopy group.
example {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i)
    [∀ i, Subsingleton (π_ 3 (X i) (x i))] : Subsingleton (π_ 3 (∀ i, X i) x) := by
  have (i : ι) : Subsingleton (HomotopyGroup (Fin 3) (X i) (ContinuousMap.eval i x)) :=
    inferInstanceAs (Subsingleton (π_ 3 (X i) (x i)))
  exact HomotopyGroup.pi_mapOfEq_eval_bijective.injective.subsingleton

end MathlibExtTest.Topology.Homotopy.HomotopyGroupPi
