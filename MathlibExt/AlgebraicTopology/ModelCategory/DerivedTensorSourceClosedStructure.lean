/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceCoherence
public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceAdjunction

/-!
# The closed structure of the actual chosen derived tensor

Each right adjoint is the previously constructed original `Hom(QX, R-)`
functor. Its adjunction is the complete chosen tensor–Hom adjunction, including
the same original Hom functions, units, counits and triangles. The full
parametrized naturality is retained by the same derived bifunctor.

Source: Hovey, *Model Categories*, Proposition 4.3.1 and Theorem 4.3.2.
-/

@[expose] public section


set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory Opposite
open scoped MonoidalClosed

namespace HomotopicalAlgebra.DerivedTensorSource.MonoidalHo

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [TensorCriteria C] [SymmetricCategory C] [MonoidalClosed C]
  [IsClosedSymmetricMonoidalModelCategory C]
  (d : GeneratedFunctorialReplacements.Data (C := C))

local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)

include d

omit [SymmetricCategory C] [MonoidalClosed C]
  [IsClosedSymmetricMonoidalModelCategory C] in
/-- The produced monoidal structure has the exact original derived left tensor functor. -/
theorem tensorLeft_eq (X : Ho) :
    letI : MonoidalCategory Ho := monoidalCategory d
    tensorLeft X = (tensor d).obj X := rfl

/-- The actual original Q/R adjunction constructs closedness at every homotopy object. -/
@[instance_reducible]
def closed (X : Ho) :
    letI : MonoidalCategory Ho := monoidalCategory d
    Closed X := by
  let _ : MonoidalCategory Ho := monoidalCategory d
  exact
    { rightAdj := (derivedInternalHom d).obj (op X)
      adj := by
        change (tensor d).obj X ⊣ (derivedInternalHom d).obj (op X)
        exact DerivedTensorSourceAdjunction.adjunction d X }

/-- The whole chosen homotopy category is closed with the actual tensor–Hom adjunction. -/
@[instance_reducible]
def monoidalClosed :
    letI : MonoidalCategory Ho := monoidalCategory d
    MonoidalClosed Ho := by
  let _ : MonoidalCategory Ho := monoidalCategory d
  exact { closed := closed d }

/-- Every produced right adjoint is the same complete original derived internal-Hom functor. -/
theorem ihom_eq (X : Ho) :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI : MonoidalClosed Ho := monoidalClosed d
    ihom X = (derivedInternalHom d).obj (op X) := by
  rfl
/-- The closed adjunction retains the exact constructed tensor–Hom adjunction record. -/
theorem ihom_adjunction_eq (X : Ho) :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI : MonoidalClosed Ho := monoidalClosed d
    ihom.adjunction X = DerivedTensorSourceAdjunction.adjunction d X := by
  rfl
/-- Currying keeps the same actual full derived Hom function. -/
theorem curry_eq (X Y Z : Ho)
    (f : letI : MonoidalCategory Ho := monoidalCategory d; X ⊗ Y ⟶ Z) :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI : MonoidalClosed Ho := monoidalClosed d
    MonoidalClosed.curry f = DerivedTensorSourceAdjunction.homEquiv d X Y Z f := by
  let _ : MonoidalCategory Ho := monoidalCategory d
  let _ : MonoidalClosed Ho := monoidalClosed d
  change (DerivedTensorSourceAdjunction.adjunction d X).homEquiv Y Z f = _
  exact DerivedTensorSourceAdjunction.adjunction_homEquiv d X Y Z f

/-- Every target morphism uses the original derived internal-Hom morphism function. -/
theorem ihom_map_eq (X : Ho) {Y Z : Ho} (f : Y ⟶ Z) :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI : MonoidalClosed Ho := monoidalClosed d
    (ihom X).map f = ((derivedInternalHom d).obj (op X)).map f := by
  rfl
/-- Precomposition in the produced closed structure is the same actual first-variable
derived Hom map, as forced by the complete original parametrized adjunction. -/
theorem ihom_pre_eq {X Y : Ho} (f : X ⟶ Y) :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI : MonoidalClosed Ho := monoidalClosed d
    MonoidalClosed.pre f = (derivedInternalHom d).map f.op := by
  let _ : MonoidalCategory Ho := monoidalCategory d
  let _ : MonoidalClosed Ho := monoidalClosed d
  apply NatTrans.ext
  funext Z
  let B := ((derivedInternalHom d).obj (op Y)).obj Z
  have hpre := MonoidalClosed.curry_uncurry ((MonoidalClosed.pre f).app Z)
  rw [MonoidalClosed.uncurry_pre, curry_eq] at hpre
  have h := DerivedTensorSourceAdjunction.homEquiv_naturality_parameter d f B Z
    ((DerivedTensorSourceAdjunction.adjunction d Y).counit.app Z)
  have hc : DerivedTensorSourceAdjunction.homEquiv d Y B Z
      ((DerivedTensorSourceAdjunction.adjunction d Y).counit.app Z) = 𝟙 B := by
    rw [← DerivedTensorSourceAdjunction.adjunction_homEquiv]
    rw [← (DerivedTensorSourceAdjunction.adjunction d Y).homEquiv_symm_id Z, Equiv.apply_symm_apply]
  rw [hc, Category.id_comp] at h
  exact hpre.symm.trans h

/-- Every contravariant source arrow in the closed internal-Hom bifunctor retains its
original complete derived internal-Hom arrow. -/
theorem internalHom_map_eq {X Y : (Ho)ᵒᵖ} (f : X ⟶ Y) :
    letI : MonoidalCategory Ho := monoidalCategory d
    letI : MonoidalClosed Ho := monoidalClosed d
    (MonoidalClosed.internalHom (C := Ho)).map f = (derivedInternalHom d).map f := by
  let _ : MonoidalCategory Ho := monoidalCategory d
  let _ : MonoidalClosed Ho := monoidalClosed d
  exact ihom_pre_eq d f.unop

end HomotopicalAlgebra.DerivedTensorSource.MonoidalHo
