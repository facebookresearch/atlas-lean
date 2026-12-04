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

example {X Y : Jᵒᵖ ⥤ C} (f : X ⟶ Y) :
    (TensorCoend.functor T' K).map (Functor.whiskerRight f G) ≫
        (TensorCoend.forgetIso T K G T' e Y).inv =
      (TensorCoend.forgetIso T K G T' e X).inv ≫ G.map ((TensorCoend.functor T K).map f) := by
  apply (cancel_mono (TensorCoend.forgetIso T K G T' e Y).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [TensorCoend.forgetIso_naturality T K G T' e, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp]

end Coends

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
