/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.AlgebraicTopology.ModelCategory.DerivedTensorSourceAdjunctionSource
public import MathlibExt.CategoryTheory.Localization.ParametrizedHomExtension

/-!
# The complete chosen derived tensor–internal-Hom adjunction

The original Q/R Hom bijections and all three original-variable naturalities
construct the full parametrized adjunction through the reusable heterogeneous
localization extension. The same actual maps supply all units, counits and
triangles on the whole canonical homotopy category.

Source: Hovey, *Model Categories*, Proposition 4.3.1.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u v
open CategoryTheory Limits MonoidalCategory MorphismProperty Functor Opposite
open scoped MonoidalCategory MonoidalClosed

namespace HomotopicalAlgebra.DerivedTensorSourceAdjunction
variable {C : Type u} [Category.{v} C] [ModelCategory C]
  [MonoidalCategory C] [DerivedTensorSource.TensorCriteria C] [SymmetricCategory C]
    [MonoidalClosed C]
  [IsClosedSymmetricMonoidalModelCategory C]
local notation "Ho" => MorphismProperty.Localization (weakEquivalences C)
local notation "π" => MorphismProperty.Q (weakEquivalences C)
open DerivedTensorSource DerivedTensorSourceAdjunctionSource

/-- Every original homotopy object has the actual Q/R tensor-Hom bijection. -/
def homEquiv (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (A B Z : Ho) :
    (((tensor q).obj A).obj B ⟶ Z) ≃ (B ⟶ ((derivedInternalHom q r).obj (op A)).obj Z) :=
  Localization.ParametrizedHomExtension.homEquiv
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (tensor q) (derivedInternalHom q r) (representedHomEquiv q r) A B Z

/-- This full function retains the exact original represented Q/R Hom function. -/
theorem homEquiv_source (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (X Y Z : C) :
    homEquiv q r ((π).obj X) ((π).obj Y) ((π).obj Z) = representedHomEquiv q r X Y Z := rfl

/-- The actual full Hom function is natural in every homotopy-category second-variable arrow. -/
theorem homEquiv_naturality_source (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C))
    (A : Ho) {B B' : Ho} (f : B ⟶ B') (Z : Ho) (g : ((tensor q).obj A).obj B' ⟶ Z) :
    homEquiv q r A B Z (((tensor q).obj A).map f ≫ g) = f ≫ homEquiv q r A B' Z g :=
  Localization.ParametrizedHomExtension.homEquiv_naturality_source
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (tensor q) (derivedInternalHom q r) (representedHomEquiv q r)
    (representedHomEquiv_source q r) A f Z g

/-- The same full Hom function is natural in every homotopy-category target arrow. -/
theorem homEquiv_naturality_target (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C))
    (A B : Ho) {Z Z' : Ho} (f : Z ⟶ Z') (g : ((tensor q).obj A).obj B ⟶ Z) :
    homEquiv q r A B Z' (g ≫ f) =
      homEquiv q r A B Z g ≫ ((derivedInternalHom q r).obj (op A)).map f :=
  Localization.ParametrizedHomExtension.homEquiv_naturality_target
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (tensor q) (derivedInternalHom q r) (representedHomEquiv q r)
    (representedHomEquiv_target q r) A B f g

/-- Parameter naturality holds for every homotopy-category tensor-parameter arrow. -/
theorem homEquiv_naturality_parameter (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C))
    {A A' : Ho} (f : A ⟶ A') (B Z : Ho) (g : ((tensor q).obj A').obj B ⟶ Z) :
    homEquiv q r A B Z (((tensor q).map f).app B ≫ g) =
      homEquiv q r A' B Z g ≫ ((derivedInternalHom q r).map f.op).app Z :=
  Localization.ParametrizedHomExtension.homEquiv_naturality_parameter
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (tensor q) (derivedInternalHom q r) (representedHomEquiv q r)
    (representedHomEquiv_parameter q r) f B Z g

/-- Each actual derived tensor parameter has the full constructed tensor–Hom adjunction. -/
def adjunction (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (A : Ho) :
    (tensor q).obj A ⊣ (derivedInternalHom q r).obj (op A) :=
  Localization.ParametrizedHomExtension.adjunction
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (tensor q) (derivedInternalHom q r) (representedHomEquiv q r)
    (representedHomEquiv_source q r) (representedHomEquiv_target q r) A

/-- The actual adjunction has the same complete original Q/R Hom function. -/
theorem adjunction_homEquiv (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (A B Z : Ho)
    (f : ((tensor q).obj A).obj B ⟶ Z) :
    (adjunction q r A).homEquiv B Z f = homEquiv q r A B Z f :=
  Localization.ParametrizedHomExtension.adjunction_homEquiv
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (tensor q) (derivedInternalHom q r) (representedHomEquiv q r)
    (representedHomEquiv_source q r) (representedHomEquiv_target q r) A B Z f

/-- The complete two-variable derived tensor–internal-Hom adjunction. -/
def parametrizedAdjunction (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) :
    tensor q ⊣₂ derivedInternalHom q r :=
  Localization.ParametrizedHomExtension.parametrizedAdjunction
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (tensor q) (derivedInternalHom q r) (representedHomEquiv q r)
    (representedHomEquiv_source q r) (representedHomEquiv_target q r)
    (representedHomEquiv_parameter q r)

/-- Every original represented triple keeps the original constructed Q/R bijection. -/
theorem parametrizedAdjunction_homEquiv_source (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C))
    (X Y Z : C) (f : ((tensor q).obj ((π).obj X)).obj ((π).obj Y) ⟶ (π).obj Z) :
    (parametrizedAdjunction q r).homEquiv f = representedHomEquiv q r X Y Z f :=
  Localization.ParametrizedHomExtension.parametrizedAdjunction_source
    (weakEquivalences C) (weakEquivalences C) (weakEquivalences C)
    (tensor q) (derivedInternalHom q r) (representedHomEquiv q r)
    (representedHomEquiv_source q r) (representedHomEquiv_target q r)
      (representedHomEquiv_parameter q r) X Y Z f

/-- Every actual derived tensor parameter keeps the complete unit/counit left triangle. -/
theorem left_triangle (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (A B : Ho) :
    ((tensor q).obj A).map ((adjunction q r A).unit.app B) ≫
      (adjunction q r A).counit.app (((tensor q).obj A).obj B) = 𝟙 _ :=
  (adjunction q r A).left_triangle_components B

/-- Every actual derived internal-Hom parameter keeps the full right triangle. -/
theorem right_triangle (q : CofibrantReplacementData (C := C))
    (r : FibrantReplacementData (C := C)) (A Z : Ho) :
    (adjunction q r A).unit.app (((derivedInternalHom q r).obj (op A)).obj Z) ≫
      ((derivedInternalHom q r).obj (op A)).map ((adjunction q r A).counit.app Z) = 𝟙 _ :=
  (adjunction q r A).right_triangle_components Z
end HomotopicalAlgebra.DerivedTensorSourceAdjunction
