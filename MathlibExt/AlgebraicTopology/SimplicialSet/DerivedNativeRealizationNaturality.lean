/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationTensor

/-!
# Naturality of the native chosen-replacement realization comparison

For two maps of the original diagrams, the comparison square uses the actual generated
replacement functor on each map, its counit on the tensor, and the native coend maps.
Localizing that square gives naturality of the specified comparison isomorphism on those
original maps; no coherence on a derived bifunctor is asserted.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w wκ uH vH

open CategoryTheory Limits MorphismProperty Opposite MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar)

namespace SSet.DerivedNativeRealizationTensor

variable [ModelCategory SSet.{w}]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "Gen" => TensorCoend.diagram (Functor.flip scalar) SSet.stdSimplex

/-- The target action on two diagram maps retains both original coend injection equations. -/
theorem comparison_target_map_ι {X X' Y Y' : SimplicialObject SSet.{w}}
    (f : X ⟶ X') (g : Y ⟶ Y') (j : SimplexCategory) :
    (coend.ι ((Gen).obj ((Q).obj X)) j ⊗ₘ coend.ι ((Gen).obj ((Q).obj Y)) j) ≫
        (realization.map ((Q).map f) ⊗ₘ realization.map ((Q).map g)) =
      (((scalar.obj (SSet.stdSimplex.obj j)).map (((Q).map f).app (op j)) ≫
          coend.ι ((Gen).obj ((Q).obj X')) j) ⊗ₘ
        ((scalar.obj (SSet.stdSimplex.obj j)).map (((Q).map g).app (op j)) ≫
          coend.ι ((Gen).obj ((Q).obj Y')) j)) := by
  rw [tensorHom_comp_tensorHom, TensorCoend.map_ι, TensorCoend.map_ι]
  rfl

/-- Both maps of the original diagrams commute with the actual chosen comparison before
localization. The source map uses the outer replacement of the tensor of the two Q-maps. -/
theorem comparison_naturality {X X' Y Y' : SimplicialObject SSet.{w}}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    realization.map ((Q).map ((Q).map f ⊗ₘ (Q).map g)) ≫ comparison d X' Y' =
      comparison d X Y ≫ (realization.map ((Q).map f) ⊗ₘ realization.map ((Q).map g)) := by
  let p := (Q).map f ⊗ₘ (Q).map g
  have hn : (Q).map p ≫ (q).app ((Q).obj X' ⊗ (Q).obj Y') =
      (q).app ((Q).obj X ⊗ (Q).obj Y) ≫ p := (q).naturality p
  change realization.map ((Q).map p) ≫ comparison d X' Y' = _
  simp only [comparison, Category.assoc]
  rw [← realization.map_comp_assoc, hn, realization.map_comp, Category.assoc]
  rw [HomotopicalAlgebra.RealizationTensorDiagonal.comparison_naturality]

variable {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {L : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

/-- The specified localized isomorphisms commute with the images of both original diagram maps. -/
theorem localizedComparison_naturality {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
    [loc.IsLocalization (weakEquivalences SSet.{w})]
    {X X' Y Y' : SimplicialObject SSet.{w}} (f : X ⟶ X') (g : Y ⟶ Y') :
    loc.map (realization.map ((Q).map ((Q).map f ⊗ₘ (Q).map g))) ≫
        (localizedComparison d tc sk cof_cof cof_triv hcof loc X' Y').hom =
      (localizedComparison d tc sk cof_cof cof_triv hcof loc X Y).hom ≫
        loc.map (realization.map ((Q).map f) ⊗ₘ realization.map ((Q).map g)) := by
  change loc.map (realization.map ((Q).map ((Q).map f ⊗ₘ (Q).map g))) ≫
      loc.map (comparison d X' Y') = loc.map (comparison d X Y) ≫
        loc.map (realization.map ((Q).map f) ⊗ₘ realization.map ((Q).map g))
  simp only [← Functor.map_comp, comparison_naturality d f g]

end SSet.DerivedNativeRealizationTensor
