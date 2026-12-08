/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.LocalCoefficientSystem

/-!
# Local coefficient systems: the collected statement

Transport, its composition law, restriction to a basepoint and the constant system, collected
from `MathlibExt.AlgebraicTopology.LocalCoefficientSystem` in one statement.

Reference: A. Hatcher, *Algebraic Topology*, §3.H, “Local Coefficients.”
-/

@[expose] public section

open CategoryTheory

universe u v

namespace LocalCoefficientSystem

/-- **Local coefficient systems.** A local system of abelian groups on `X` is a functor from the
fundamental groupoid of `X` to abelian groups. The transport along a path class from `x` to `y`
is an isomorphism of the fibres at `x` and `y` whose forward map is the functor's map, and
transport along `p` then `q` is the composite of the two transports in that order. When `X` is
path-connected, the monodromy equivalence at a point `x` between local systems and abelian groups
with an action of the fundamental group at `x` sends a system to its fibre at `x`, with each loop
class acting by the functor's map, and sends a morphism to its component at `x`. The constant
system with fibre `A` has fibre `A` at every point and identity transport.

Source: A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.H,
“Local Coefficients”. -/
theorem localCoefficientSystems_spec (X : Type u) [TopologicalSpace X] :
    (∀ (L : LocalCoefficientSystem.{u, v} X) {x y : X} (p : Path.Homotopic.Quotient x y),
      (L.transport p).hom = L.map (X := ⟨x⟩) (Y := ⟨y⟩) p) ∧
    (∀ (L : LocalCoefficientSystem.{u, v} X) {x y z : X}
        (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
      L.transport (p.trans q) = L.transport p ≪≫ L.transport q) ∧
    (∀ [PathConnectedSpace X] (x : X) (L : LocalCoefficientSystem.{u, v} X),
      ((monodromyEquivalence x).functor.obj L).V = L.obj (FundamentalGroupoid.mk x) ∧
      ∀ g : FundamentalGroup X x,
        ((monodromyEquivalence x).functor.obj L).ρ g =
          show End ((monodromyEquivalence x).functor.obj L).V from
            L.map (show FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk x from g).hom) ∧
    (∀ [PathConnectedSpace X] (x : X) {L L' : LocalCoefficientSystem.{u, v} X} (f : L ⟶ L'),
      ((monodromyEquivalence x).functor.map f).hom = f.app (FundamentalGroupoid.mk x)) ∧
    (∀ (A : AddCommGrpCat.{v}),
      (∀ x : X, (constant A : LocalCoefficientSystem.{u, v} X).obj (FundamentalGroupoid.mk x) = A) ∧
      ∀ {x y : X} (p : Path.Homotopic.Quotient x y),
        (constant A : LocalCoefficientSystem.{u, v} X).transport p = Iso.refl A) :=
  ⟨fun _ _ _ _ => rfl, fun L _ _ _ p q => L.transport_trans p q,
    fun _ _ => ⟨rfl, fun _ => rfl⟩, fun _ _ _ _ => rfl,
    fun A => ⟨fun _ => rfl, fun p => constant_transport A p⟩⟩

end LocalCoefficientSystem
