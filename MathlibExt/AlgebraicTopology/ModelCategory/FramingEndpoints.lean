/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Original endpoint diagrams for functorial framings

The evaluation adjoints use the actual finite coproducts and products of
the original coefficient category. Their fold and diagonal keep every
original map, and are naturally isomorphisms in degree zero. The degree-zero maps
are the actual identity-labelled summand inclusion and factor projection. These
endpoints are used by the original Reedy frame construction.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uC vC

open CategoryTheory Limits Simplicial

namespace HomotopicalAlgebra.FramingEndpoints

variable {C : Type uC} [Category.{vC} C]

section Left

variable [HasFiniteColimits C]

/-- The finite original simplex Hom sets provide the actual finite-copy coproducts. -/
instance homCoproducts (a b : SimplexCategory) : HasCoproductsOfShape (a ⟶ b) C := by
  let : Fintype (a ⟶ b) := Fintype.ofFinite _
  exact hasColimitsOfShape_of_hasFiniteColimits C (Discrete (a ⟶ b))

/-- The original evaluation-left-adjoint cosimplicial diagram of finite copies of an object. -/
abbrev leftFree : C ⥤ CosimplicialObject C := evaluationLeftAdjoint C ⦋0⦌

/-- The original finite-copy fold to the same object's constant cosimplicial diagram. -/
def cosimplicialFold : leftFree (C := C) ⟶ CosimplicialObject.const C where
  app X :=
    { app j := Sigma.desc (fun _ : ⦋0⦌ ⟶ j => 𝟙 X)
      naturality j k f := by
        apply Sigma.hom_ext
        intro g
        simp [leftFree, evaluationLeftAdjoint] }
  naturality X Y f := by
    apply NatTrans.ext
    funext j
    apply Sigma.hom_ext
    intro g
    simp [leftFree, evaluationLeftAdjoint]

/-- Every original summand maps by the identity under the original fold. -/
@[reassoc]
theorem cosimplicialFold_ι (X : C) (j : SimplexCategory) (g : ⦋0⦌ ⟶ j) :
    Sigma.ι (fun _ : ⦋0⦌ ⟶ j => X) g ≫ ((cosimplicialFold (C := C)).app X).app j =
      𝟙 X := by
  simp [cosimplicialFold]

set_option backward.isDefEq.respectTransparency false in
/-- The original left endpoint diagram is naturally the original object in degree zero. -/
def leftDegreeZeroIso : leftFree (C := C) ⋙ (evaluation SimplexCategory C).obj ⦋0⦌ ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun X =>
      { hom := ((cosimplicialFold (C := C)).app X).app ⦋0⦌
        inv := Sigma.ι (fun _ : ⦋0⦌ ⟶ ⦋0⦌ => X) (𝟙 ⦋0⦌)
        hom_inv_id := by
          apply Sigma.hom_ext
          intro g
          have h : g = 𝟙 ⦋0⦌ := SimplexCategory.hom_zero_zero g
          subst g
          rw [← Category.assoc, cosimplicialFold_ι]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        inv_hom_id := cosimplicialFold_ι X ⦋0⦌ (𝟙 ⦋0⦌) })
    (by
      intro X Y f
      apply Sigma.hom_ext
      intro g
      simp [leftFree, evaluationLeftAdjoint, cosimplicialFold])

/-- The degree-zero isomorphism retains the original whole finite-copy fold. -/
theorem leftDegreeZeroIso_hom (X : C) :
    (leftDegreeZeroIso (C := C)).hom.app X = ((cosimplicialFold (C := C)).app X).app ⦋0⦌ := rfl

/-- Its inverse retains the original identity-labelled summand inclusion. -/
theorem leftDegreeZeroIso_inv (X : C) :
    (leftDegreeZeroIso (C := C)).inv.app X =
      Sigma.ι (fun _ : ⦋0⦌ ⟶ ⦋0⦌ => X) (𝟙 ⦋0⦌) := rfl

end Left

section Right

variable [HasFiniteLimits C]

/-- The finite original opposite-simplex Hom sets provide the actual finite powers. -/
instance homProducts (a b : SimplexCategoryᵒᵖ) : HasProductsOfShape (a ⟶ b) C := by
  let : Finite (a ⟶ b) :=
    Finite.of_injective (fun f : a ⟶ b ↦ f.unop) (fun _ _ h ↦ Quiver.Hom.unop_inj h)
  let : Fintype (a ⟶ b) := Fintype.ofFinite _
  exact hasLimitsOfShape_of_hasFiniteLimits C (Discrete (a ⟶ b))

/-- The original evaluation-right-adjoint simplicial diagram of finite powers of an object. -/
abbrev rightFree : C ⥤ SimplicialObject C := evaluationRightAdjoint C (Opposite.op ⦋0⦌)

/-- The original finite-power diagonal from the same object's constant simplicial diagram. -/
def simplicialDiagonal : SimplicialObject.const C ⟶ rightFree (C := C) where
  app X :=
    { app j := Pi.lift (fun _ : j ⟶ Opposite.op ⦋0⦌ => 𝟙 X)
      naturality j k f := by
        apply Pi.hom_ext
        intro g
        simp [rightFree, evaluationRightAdjoint] }
  naturality X Y f := by
    apply NatTrans.ext
    funext j
    apply Pi.hom_ext
    intro g
    simp [rightFree, evaluationRightAdjoint]

/-- Every original factor projection recovers the identity from the original diagonal. -/
@[reassoc]
theorem simplicialDiagonal_π (X : C) (j : SimplexCategoryᵒᵖ) (g : j ⟶ Opposite.op ⦋0⦌) :
    ((simplicialDiagonal (C := C)).app X).app j ≫ Pi.π (fun _ : j ⟶ Opposite.op ⦋0⦌ => X) g =
      𝟙 X := by
  dsimp only [simplicialDiagonal]
  exact Pi.lift_comp_π (fun _ : j ⟶ Opposite.op ⦋0⦌ => 𝟙 X) g

set_option backward.isDefEq.respectTransparency false in
/-- The original right endpoint diagram is naturally the original object in degree zero. -/
def rightDegreeZeroIso :
    rightFree (C := C) ⋙ (evaluation SimplexCategoryᵒᵖ C).obj (Opposite.op ⦋0⦌) ≅ 𝟭 C :=
  NatIso.ofComponents
    (fun X =>
      { hom := Pi.π
          (fun _ : (Opposite.op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ Opposite.op ⦋0⦌ => X)
          (𝟙 (Opposite.op ⦋0⦌))
        inv := ((simplicialDiagonal (C := C)).app X).app (Opposite.op ⦋0⦌)
        hom_inv_id := by
          apply Pi.hom_ext
          intro g
          have h : g = 𝟙 (Opposite.op ⦋0⦌) :=
            Quiver.Hom.unop_inj (SimplexCategory.hom_zero_zero g.unop)
          subst g
          rw [Category.assoc, simplicialDiagonal_π]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        inv_hom_id := simplicialDiagonal_π X (Opposite.op ⦋0⦌) (𝟙 (Opposite.op ⦋0⦌)) })
    (by
      intro X Y f
      simp [rightFree, evaluationRightAdjoint])

/-- The degree-zero isomorphism retains the original identity-labelled factor projection. -/
theorem rightDegreeZeroIso_hom (X : C) :
    (rightDegreeZeroIso (C := C)).hom.app X =
      Pi.π (fun _ : (Opposite.op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ Opposite.op ⦋0⦌ => X)
        (𝟙 (Opposite.op ⦋0⦌)) := rfl

/-- Its inverse retains the original whole finite-power diagonal. -/
theorem rightDegreeZeroIso_inv (X : C) :
    (rightDegreeZeroIso (C := C)).inv.app X =
      ((simplicialDiagonal (C := C)).app X).app (Opposite.op ⦋0⦌) := rfl

end Right

end HomotopicalAlgebra.FramingEndpoints
