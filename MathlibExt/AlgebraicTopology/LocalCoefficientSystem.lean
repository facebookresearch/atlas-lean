/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.CategoryTheory.Action.Basic
public import MathlibExt.CategoryTheory.Groupoid.ConnectedSingleObj

/-!
# Local coefficients and monodromy

A local coefficient system is a functor out of the fundamental groupoid. At a basepoint of a
path-connected space, restriction to loops identifies these systems with actions on abelian groups.

Reference: A. Hatcher, *Algebraic Topology*, §3.H, “Local Coefficients.”
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

/-- Paths between points exhibit the fundamental groupoid as a connected category. -/
instance FundamentalGroupoid.isConnectedOfPathConnected {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] : IsConnected (FundamentalGroupoid X) :=
  zigzag_isConnected fun a b ↦ Zigzag.of_hom (j₁ := a) (j₂ := b)
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath a.as b.as))

/-- A local system of abelian groups on a space sends points to abelian groups and endpoint-fixed
homotopy classes of paths to transport maps. -/
abbrev LocalCoefficientSystem (X : Type u) [TopologicalSpace X] :=
  FundamentalGroupoid X ⥤ AddCommGrpCat.{v}

namespace LocalCoefficientSystem

variable {X : Type u} [TopologicalSpace X]

/-- Transport in a local system along a path class is an isomorphism of its endpoint fibres. -/
noncomputable def transport (L : LocalCoefficientSystem.{u, v} X) {x y : X}
    (p : Path.Homotopic.Quotient x y) : L.obj ⟨x⟩ ≅ L.obj ⟨y⟩ :=
  L.mapIso ((Groupoid.isoEquivHom (FundamentalGroupoid.mk x) (.mk y)).symm p)

@[simp] theorem transport_trans (L : LocalCoefficientSystem.{u, v} X) {x y z : X}
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    L.transport (p.trans q) = L.transport p ≪≫ L.transport q := by
  apply Iso.ext
  exact L.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) p q

/-- The constant local system with fibre `A` transports every path by the identity. -/
abbrev constant (A : AddCommGrpCat.{v}) : LocalCoefficientSystem.{u, v} X :=
  (Functor.const _).obj A

@[simp] theorem constant_transport (A : AddCommGrpCat.{v}) {x y : X}
    (p : Path.Homotopic.Quotient x y) : (constant A).transport p = Iso.refl A := by
  apply Iso.ext
  rfl

/-- Inclusion of the one-object category of based loops into the fundamental groupoid. -/
def basedLoops (x : X) : SingleObj (FundamentalGroup X x) ⥤ FundamentalGroupoid X :=
  SingleObj.functor (MonoidHom.id (FundamentalGroup X x))

/-- The based-loop inclusion is an equivalence when every point can be joined to the basepoint. -/
noncomputable def basedLoopsEquivalence [PathConnectedSpace X] (x : X) :
    SingleObj (FundamentalGroup X x) ≌ FundamentalGroupoid X := by
  letI : (basedLoops x).IsEquivalence :=
    MathlibExt.CategoryTheory.Groupoid.singleObj_end_functor_isEquivalence
      (FundamentalGroupoid.mk x)
  exact (basedLoops x).asEquivalence

/-- On a path-connected space the fibre at `x`, with transport around its loops, classifies
local coefficient systems: restriction is an equivalence with abelian groups carrying an action
of the fundamental group. -/
noncomputable def monodromyEquivalence [PathConnectedSpace X] (x : X) :
    LocalCoefficientSystem.{u, v} X ≌ Action AddCommGrpCat.{v} (FundamentalGroup X x) :=
  ((basedLoopsEquivalence x).congrLeft.symm).trans
    (Action.functorCategoryEquivalence _ _).symm

end LocalCoefficientSystem
