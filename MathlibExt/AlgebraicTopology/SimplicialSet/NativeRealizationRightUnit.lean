/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationAssociativity

/-!
# The right unit of native standard-simplex realization

Realization of a constant bisimplicial set identifies with its coefficient by co-Yoneda.
For the constant standard zero simplex, its terminal-object isomorphism gives the
usual coefficient unit. The original binary comparison commutes with the right unitor,
as seen on the coend generators. No unit structure on a localization is used.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial

namespace SSet.RealizationDiagonalGenerators

/-- Diagonal restriction of the literal constant bisimplicial set is its original coefficient. -/
def diagonalConstIso (K : SSet.{w}) : diagonal ((SimplicialObject.const _).obj K) ≅ K :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro m n f
    change (𝟙 (K.obj m) ≫ K.map f) ≫ 𝟙 (K.obj n) = 𝟙 (K.obj m) ≫ K.map f
    simp only [Category.id_comp, Category.comp_id])

/-- Realize a constant bisimplicial set without changing the coefficient. -/
def realizationConstIso (K : SSet.{w}) :
    realization.obj ((SimplicialObject.const _).obj K) ≅ K :=
  diagonalIso ((SimplicialObject.const _).obj K) ≪≫ diagonalConstIso K

/-- On a coend generator, the constant realization comparison is the identity on its coefficient. -/
theorem realizationConstIso_generator (K : SSet.{w}) {m i : SimplexCategory}
    (u : m ⟶ i) (x : K.obj (op m)) :
    (realizationConstIso K).hom.app (op m)
      (generator ((SimplicialObject.const _).obj K) u x) = x := by
  change (toDiagonal ((SimplicialObject.const _).obj K)).app (op m)
    (generator ((SimplicialObject.const _).obj K) u x) = x
  rw [toDiagonal_generator]
  rfl

/-- The actual constant zero-simplex diagram used for the unit. -/
abbrev unitDiagram : SimplicialObject SSet.{w} := (SimplicialObject.const _).obj (Δ[0] : SSet.{w})

/-- Use the terminality of the original zero simplex to identify it with the tensor unit. -/
def zeroSimplexUnitIso : (Δ[0] : SSet.{w}) ≅ 𝟙_ SSet.{w} :=
  stdSimplex.isTerminalObj₀.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

/-- The original realized constant zero simplex is the usual tensor unit. -/
def realizationUnitIso : realization.obj unitDiagram.{w} ≅ 𝟙_ SSet.{w} :=
  realizationConstIso (Δ[0] : SSet.{w}) ≪≫ zeroSimplexUnitIso

/-- The original right unitor with the literal constant zero simplex as unit representative. -/
def rightUnitMap (X : SimplicialObject SSet.{w}) : X ⊗ unitDiagram.{w} ⟶ X :=
  (X ◁ (SimplicialObject.const _).map zeroSimplexUnitIso.{w}.hom) ≫ (ρ_ X).hom

/-- The diagram unit map retains the first coefficient on an original pair of simplices. -/
theorem rightUnitMap_apply (X : SimplicialObject SSet.{w}) (m i : SimplexCategoryᵒᵖ)
    (x : (X.obj i).obj m) (y : (Δ[0] : SSet.{w}).obj m) :
    ((rightUnitMap X).app i).app m ⟨x, y⟩ = x := rfl

/-- The native binary realization comparison satisfies the right unit equation for the literal
constant zero simplex, with the original diagram and coefficient unitors. -/
theorem comparison_right_unit (X : SimplicialObject SSet.{w}) :
    comparison X unitDiagram.{w} ≫ (realization.obj X ◁ realizationUnitIso.{w}.hom) ≫
      (ρ_ (realization.obj X)).hom = realization.map (rightUnitMap X) := by
  apply (cancel_epi (diagonalIso (X ⊗ unitDiagram.{w})).inv).mp
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨x, y⟩
  change (ρ_ (realization.obj X)).hom.app m
      ((realization.obj X ◁ realizationUnitIso.{w}.hom).app m
        ((comparison X unitDiagram.{w}).app m
          (generator (X ⊗ unitDiagram.{w}) (𝟙 m.unop) ⟨x, y⟩))) =
    (realization.map (rightUnitMap X)).app m
      (generator (X ⊗ unitDiagram.{w}) (𝟙 m.unop) ⟨x, y⟩)
  rw [comparison_identity_generator, realization_map_identity_generator]
  rfl

end SSet.RealizationDiagonalGenerators
