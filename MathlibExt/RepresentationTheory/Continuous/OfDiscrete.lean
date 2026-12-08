/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Discrete topological representations from group actions

For a ring `k` with the discrete topology and a `k`-module `V` with a distributive action of a
monoid `G` that commutes with the scalar action of `k`, `TopRep.ofDiscrete k G V` is the object
of `TopRep k G` whose carrier is `V` with the discrete topology, on which `g : G` acts by
`v ↦ g • v`. The discrete topology lives only inside this object: no topology instance on `V` is
introduced, so `V` stays free to carry another topology elsewhere. `TopRep` asks for no
continuity in `G`; for a topological group `G`, `TopRep.ofDiscrete_isOpen_setOf_smul_eq_iff`
identifies the set of elements fixing a point with its stabilizer, the form of the
open-stabilizer condition on discrete modules.

Also provided: the morphism `TopRep.ofDiscreteHom` built from a `G`-equivariant `k`-linear map,
and the instance saying that the carrier of `TopRep.ofDiscrete k G V` is discrete.
`TopRep.ofDiscrete` is `implicit_reducible`, so that its carrier unifies with `V` when implicit
arguments are checked, which lets `simp` close goals stated with either type.
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace TopRep

section Monoid

variable (k : Type u) (G : Type v) (V : Type w) [Ring k] [TopologicalSpace k] [DiscreteTopology k]
  [Monoid G] [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V]

/-- The topological representation of `G` over `k` whose underlying `k`-module is `V` with the
discrete topology, on which `g : G` acts by `v ↦ g • v`. Here `k` is a ring with the discrete
topology, `G` is a monoid acting distributively on the `k`-module `V`, and the actions of `G` and
`k` on `V` commute. The discrete topology is part of this object only: `V` itself gets no
topology instance. -/
-- `implicit_reducible` lets the carrier `ofDiscrete k G V` unify with `V` when implicit
-- arguments are checked, so `simp` closes goals stated at either type.
@[implicit_reducible]
def ofDiscrete : TopRep.{w} k G :=
  letI : TopologicalSpace V := ⊥
  haveI : DiscreteTopology V := ⟨rfl⟩
  haveI : IsTopologicalAddGroup V := isTopologicalAddGroup_of_discreteTopology
  haveI : ContinuousSMul k V := ⟨continuous_of_discreteTopology⟩
  of (ContRepresentation.ofMonoidHom
    { toFun g := ⟨DistribMulAction.toModuleEnd k V g, continuous_of_discreteTopology⟩
      map_one' := by ext v; exact one_smul G v
      map_mul' g h := by ext v; exact mul_smul g h v })

-- The carrier of `ofDiscrete k G V` carries the discrete topology.
instance ofDiscrete.instDiscreteTopology : DiscreteTopology (ofDiscrete k G V) := ⟨rfl⟩

-- An element `g : G` acts on `ofDiscrete k G V` by `v ↦ g • v`.
@[simp]
theorem ofDiscrete_ρ_apply (g : G) (v : V) : (ofDiscrete k G V).ρ g v = g • v := rfl

variable {k G V} {W : Type w} [AddCommGroup W] [Module k W] [DistribMulAction G W]
  [SMulCommClass G k W]

-- A `G`-equivariant `k`-linear map `f : V → W`, as a morphism
-- `ofDiscrete k G V ⟶ ofDiscrete k G W`; it is continuous because its source is discrete.
def ofDiscreteHom (f : V →ₗ[k] W) (hf : ∀ (g : G) (v : V), f (g • v) = g • f v) :
    ofDiscrete k G V ⟶ ofDiscrete k G W :=
  ConcreteCategory.ofHom (C := TopRep k G)
    { toLinearMap := f
      cont := continuous_of_discreteTopology
      isIntertwining' g := by ext v; exact hf g v }

-- The morphism `ofDiscreteHom f hf` sends `v` to `f v`.
@[simp]
theorem ofDiscreteHom_apply (f : V →ₗ[k] W) (hf : ∀ (g : G) (v : V), f (g • v) = g • f v)
    (v : V) : (ofDiscreteHom f hf).hom v = f v := rfl

end Monoid

section Group

variable (k : Type u) (G : Type v) (V : Type w) [Ring k] [TopologicalSpace k] [DiscreteTopology k]
  [Group G] [TopologicalSpace G] [AddCommGroup V] [Module k V] [DistribMulAction G V]
  [SMulCommClass G k V]

-- The elements of `G` fixing `y` in `ofDiscrete k G V` form an open set exactly when the
-- stabilizer of `y` is open.
theorem ofDiscrete_isOpen_setOf_smul_eq_iff (y : V) :
    IsOpen {x : G | (ofDiscrete k G V).ρ x y = y} ↔
      IsOpen (MulAction.stabilizer G y : Set G) := Iff.rfl

end Group

end TopRep
