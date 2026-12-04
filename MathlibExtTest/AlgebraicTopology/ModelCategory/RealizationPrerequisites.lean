/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.OriginalParametrizedTransport
public import MathlibExt.CategoryTheory.Limits.InitialConstAdjunction
public import MathlibExt.CategoryTheory.Limits.Shapes.TensorCoendAugmentation
public import MathlibExt.AlgebraicTopology.ModelCategory.ReedyGenerated
public import MathlibExt.AlgebraicTopology.SimplicialObject.CotensorMatchingNaturality
public import MathlibExt.AlgebraicTopology.SimplicialSet.ProdStdSimplexOneCompat
public import MathlibExt.AlgebraicTopology.SimplicialSet.StandardSimplexBoundaryColimit

/-! Integration clients for the original tensor-coend, matching and prism constructions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
universe w uJ vJ uS vS uC vC uD vD uP vP uV vV
open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

namespace RealizationPrerequisites

section Parametrized

variable {P : Type uP} [Category.{vP} P] {V : Type uV} [Category.{vV} V]
  {S : Type uS} [Category.{vS} S] {D : Type uD} [Category.{vD} D]
  {F : P ⥤ V ⥤ D} {G : Pᵒᵖ ⥤ D ⥤ V} (adj : F ⊣₂ G)
  {H : S ⥤ V} {R : V ⥤ S} (a : H ⊣ R)

example {X X' : P} (i : X ⟶ X') (K : S) (Y : D)
    (f : (F.obj X').obj (H.obj K) ⟶ Y) :
    (ParametrizedAdjunction.OriginalTransport.scalarAdjunction adj a).homEquiv
        ((F.map i).app (H.obj K) ≫ f) =
      (ParametrizedAdjunction.OriginalTransport.scalarAdjunction adj a).homEquiv f ≫
        R.map ((G.map i.op).app Y) :=
  (ParametrizedAdjunction.OriginalTransport.scalarAdjunction adj a).homEquiv_naturality_one i f

end Parametrized

section Coends

variable {J : Type uJ} [Category.{vJ} J] {S : Type uS} [Category.{vS} S]
  {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  (T : C ⥤ S ⥤ C) (K : J ⥤ S) (G : C ⥤ D) (T' : D ⥤ S ⥤ D)
  (e : T ⋙ (Functor.whiskeringRight S C D).obj G ≅ G ⋙ T')
  [∀ F : Jᵒᵖ ⥤ J ⥤ C, HasCoend F]
  [∀ F : Jᵒᵖ ⥤ J ⥤ D, HasCoend F]
  [∀ F : Jᵒᵖ ⥤ J ⥤ C, PreservesColimit (multispanIndexCoend F).multispan G]

-- The identification at the terminal index is a parameter, not a tensor unitor.
example (X : Jᵒᵖ ⥤ C) (A : C) (p : X ⟶ (Functor.const Jᵒᵖ).obj A)
    (t : J) (ht : IsTerminal t) (u : (T.obj A).obj (K.obj t) ≅ A) (j : J) :
    coend.ι ((TensorCoend.diagram T K).obj X) j ≫ TensorCoend.augmentationTo T K X A p t ht u =
      (T.map (p.app (op j))).app (K.obj j) ≫
        (T.obj A).map (K.map (ht.from j)) ≫ u.hom :=
  TensorCoend.augmentationTo_ι T K X A p t ht u j

example {X Y : Jᵒᵖ ⥤ C} (f : X ⟶ Y) :
    (TensorCoend.functor T' K).map (Functor.whiskerRight f G) ≫
        (TensorCoend.forgetIso T K G T' e Y).inv =
      (TensorCoend.forgetIso T K G T' e X).inv ≫ G.map ((TensorCoend.functor T K).map f) := by
  apply (cancel_mono (TensorCoend.forgetIso T K G T' e Y).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [TensorCoend.forgetIso_naturality T K G T' e, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

end Coends

section BoundaryAugmentation

open SSet.StandardSimplexBoundaryColimit

private def zeroWeightUnit (A : SSet.{w}) : A ⊗ Δ[0] ≅ A :=
  (tensorLeft A).mapIso
    (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit) ≪≫ ρ_ A

private abbrev simplexWeights : SimplexCategory ⥤ SSet.{w} := SSet.stdSimplex

private abbrev faceDiagram (simplex : SimplexCategory) :
    SimplexCategory.reedy.Latching simplex ⥤ SSet.{w} :=
  SimplexCategory.reedy.latchingDiagram simplexWeights simplex

-- Augment the coend of the latching colimit to the simplex via its boundary.
-- On a face and a coend generator this uses the original simplex face map.
example (simplex : SimplexCategory) (face : SimplexCategory.reedy.Latching simplex)
    (j : SimplexCategory) :
    (colimit.ι (faceDiagram.{w} simplex) face ▷ simplexWeights.obj j) ≫
        coend.ι ((TensorCoend.diagram (curriedTensor SSet.{w}) simplexWeights).obj
          ((Functor.const SimplexCategoryᵒᵖ).obj (colimit (faceDiagram simplex)))) j ≫
        TensorCoend.augmentationTo (curriedTensor SSet.{w}) simplexWeights _
          (simplexWeights.obj simplex)
          ((Functor.const SimplexCategoryᵒᵖ).map ((colimitIso simplex).hom ≫
            (SSet.boundary simplex.len).ι))
          ⦋0⦌ SimplexCategory.isTerminalZero (zeroWeightUnit (simplexWeights.obj simplex)) =
      (simplexWeights.map (SimplexCategory.reedy.latchingArrow face) ▷ simplexWeights.obj j) ≫
        (simplexWeights.obj simplex ◁ simplexWeights.map (SimplexCategory.isTerminalZero.from j)) ≫
        (zeroWeightUnit (simplexWeights.obj simplex)).hom := by
  rw [TensorCoend.augmentationTo_ι]
  change (_ ▷ simplexWeights.obj j) ≫
    (((colimitIso simplex).hom ≫ (SSet.boundary simplex.len).ι) ▷ simplexWeights.obj j) ≫ _ = _
  rw [← Category.assoc, ← comp_whiskerRight, colimitIso_ι_hom_assoc, boundaryCocone_ι]
  rfl

end BoundaryAugmentation

section Prisms

variable {p : ℕ} {Y Z : SSet.{w}}
  (h : Fin (p + 1) → ((Δ[p + 1] : SSet.{w}) ⟶ Y))
  (hh : ∀ i : Fin p,
    SSet.stdSimplex.map (SimplexCategory.δ i.succ.castSucc) ≫ h i.castSucc =
      SSet.stdSimplex.map (SimplexCategory.δ i.succ.castSucc) ≫ h i.succ)

def glued : (Δ[p] : SSet.{w}) ⊗ Δ[1] ⟶ Y :=
  (SSet.prodStdSimplex₁.exists_desc h hh).choose

theorem glued_cell (i : Fin (p + 1)) :
    SSet.prodStdSimplex₁.ι i ≫ glued h hh = h i :=
  (SSet.prodStdSimplex₁.exists_desc h hh).choose_spec i

include hh in
theorem postcomp_agree (f : Y ⟶ Z) (i : Fin p) :
    SSet.stdSimplex.map (SimplexCategory.δ i.succ.castSucc) ≫ (h i.castSucc ≫ f) =
      SSet.stdSimplex.map (SimplexCategory.δ i.succ.castSucc) ≫ (h i.succ ≫ f) := by
  rw [← Category.assoc, ← Category.assoc, hh i]

theorem prism_postcomp (f : Y ⟶ Z) :
    glued h hh ≫ f = glued (fun i => h i ≫ f) (postcomp_agree h hh f) := by
  apply SSet.prodStdSimplex₁.hom_ext
  intro i
  rw [← Category.assoc, glued_cell, glued_cell]

end Prisms

section ScalarMatching

example (j : SimplexCategory) :
    Arrow.mk (ReedyStructure.matchingMap SimplexCategory.reedyOp
      (SimplicialCotensorMatching.resolution (𝟭 SSet.{w}ᵒᵖ)) (op j)) ≅
        Arrow.mk ((𝟭 SSet.{w}ᵒᵖ).map (SSet.boundary j.len).ι.op) :=
  SimplicialCotensorMatching.matchingArrowIso (𝟭 SSet.{w}ᵒᵖ) (𝟭 SSet.{w}ᵒᵖ)
    (Adjunction.id (C := SSet.{w}ᵒᵖ)) j

end ScalarMatching

section GeneratedReedy

open HomotopicalAlgebra
variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  {κ : Cardinal.{w}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData C κ)
  [∀ j, HasLimitsOfShape (SimplexCategory.reedyOp.Matching j) C]
  [∀ j, HasColimitsOfShape (SimplexCategory.reedyOp.Latching j) C]

example {X Y Z : SimplicialObject C} (f : X ⟶ Y) (g : X ⟶ Z)
    (hf : ∀ j, cofibrations C (ReedyStructure.latchingCorner SimplexCategory.reedyOp f j)) :
    letI := ReedyModel.generatedModelCategory SimplexCategory.reedyOp d
    cofibrations (SimplicialObject C) (pushout.inr f g) := by
  let _ := ReedyModel.generatedModelCategory SimplexCategory.reedyOp d
  have h : cofibrations (SimplicialObject C) f := hf
  exact (cofibrations (SimplicialObject C)).pushout_inr f g h

end GeneratedReedy
end RealizationPrerequisites
