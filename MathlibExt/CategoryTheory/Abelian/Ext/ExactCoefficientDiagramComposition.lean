/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientDiagramFunctor

/-!
# Identity, composition and scalar coherence of actual exact coefficient diagrams

The original native exact diagram and coefficient maps retain their actual
identity and composition laws. Scalar restriction changes only the original
ring representation and therefore commutes with the canonical exact-diagram
End ring map. All equalities are on the original diagram data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC uD vD uE vE uA uB

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {A : Type uA} {B : Type uB} [Ring A] [Ring B]

/-- **Identity exact transport retains the original native paired diagram functor.**
For an abelian category `C`, the actual exact diagram functor of `𝟭 C` is the
native identity on the original paired diagrams and compatible maps.

Source: native identity functor object/maps and the original diagram data.
-/
theorem exactDiagramFunctor_id : exactDiagramFunctor (𝟭 C) = 𝟭 _ := rfl

/-- **Identity exact coefficient transport retains every original ring representation.**
For an original coefficient ring `A`, exact transport by `𝟭 C` is identity on
the original coefficient diagrams and intertwining maps.

Source: native identity diagram and canonical End ring-map identity.
-/
theorem exactCoefficientFunctor_id :
    exactCoefficientFunctor (A := A) (𝟭 C) = 𝟭 _ := rfl

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Composed exact functors retain the original whole-diagram composition.**
For exact additive `F:C→D`, `G:D→E`, the original maps of `F⋙G` are the successive
native maps of the actual paired short complexes.

Source: native functor composition on the original five objects and two sequence maps.
-/
theorem exactDiagramFunctor_comp :
    exactDiagramFunctor (F ⋙ G) = exactDiagramFunctor F ⋙ exactDiagramFunctor G := rfl

/-- **Composed exact coefficient transport retains the actual canonical End action.**
For original ring `A`, exact `F,G`, and coefficient diagram `S`, both paths use
the original representation followed by the successive canonical exact-diagram End maps.

Source: actual native exact functor composition and canonical End ring-map composition.
-/
theorem exactCoefficientFunctor_comp :
    exactCoefficientFunctor (A := A) (F ⋙ G) =
      exactCoefficientFunctor F ⋙ exactCoefficientFunctor G := rfl

/-- **Original scalar restriction commutes with actual exact coefficient transport.**
For `χ:A→B` and exact `F:C→D`, both paths retain the original diagram and send
its ring representation to \(F_*\rho\chi\).

Source: associativity of the original ring representation and canonical End-map composition.
-/
theorem exactCoefficientFunctor_restrict (χ : A →+* B) :
    restrictFunctor (C := C) χ ⋙ exactCoefficientFunctor F =
      exactCoefficientFunctor F ⋙ restrictFunctor (C := D) χ := rfl

/-- **The transported original first-sequence middle component is its actual native F-map.**
For exact `F` and original paired map `b:S→T`, the middle component is
\(F(b.\tau_2)\), with no new map or coefficient hypothesis.

Source: the native actual short-complex transport of the original paired morphism.
-/
theorem exactDiagramMap_middle
    {S T : KernelObstructionDiagram C} (b : S ⟶ T) :
    (exactDiagramMap F b).val.1.τ₂ = F.map b.val.1.τ₂ := rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
