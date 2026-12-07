/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EvaluationAt
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Evaluation
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CopyHom
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Ext
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso
import MathlibExt.CategoryTheory.Bicategory.Normalize.Prove

/-!
# Fixed-object evaluation and the established binary evaluator

Restrict the existing binary `eval` along its original strictly unitary
product section. Its weak identity image is removed by the given mapId and
right unitor. The complete transported pseudofunctor is the canonical strict
object evaluator, including both original comparison Isos.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe w₀ v₀ u₀ w₁ v₁ u₁

variable {A : Type u₀} [Bicategory.{w₀, v₀} A]
variable {C : Type u₁} [Bicategory.{w₁, v₁} C]

/-- The original binary evaluator restricted at an object with its actual section constraints. -/
def fixedEvaluation (a : A) : (A ⥤ᵖ C) ⥤ᵖ C :=
  (Bicategory.Prod.sectL (A ⥤ᵖ C) a).toPseudofunctor.comp Pseudofunctor.eval

/-- The fixed evaluator retains the original mapped identity in every arrow. -/
theorem fixedEvaluation_map (a : A) {F G : A ⥤ᵖ C} (eta : F ⟶ G) :
    (fixedEvaluation a).map eta = eta.app a ≫ G.map (𝟙 a) := rfl

/-- The restricted evaluator keeps the whole original binary unit comparison. -/
theorem fixedEvaluation_mapId (a : A) (F : A ⥤ᵖ C) :
    (fixedEvaluation a).mapId F = evalMapId (F, a) := by
  apply Iso.ext
  change Pseudofunctor.eval.map₂ (𝟙 (𝟙 (F, a))) ≫ (evalMapId (F, a)).hom =
    (evalMapId (F, a)).hom
  rw [PrelaxFunctor.map₂_id]
  exact Category.id_comp _

/-- The restricted compositor keeps the original section left unitor and binary compositor. -/
theorem fixedEvaluation_mapComp (a : A) {F G H : A ⥤ᵖ C}
    (eta : F ⟶ G) (theta : G ⟶ H) :
    (fixedEvaluation a).mapComp eta theta =
      whiskerLeftIso (eta.app a ≫ theta.app a) (H.map₂Iso (λ_ (𝟙 a)).symm) ≪≫
        evalMapComp ((eta, 𝟙 a) : (F, a) ⟶ (G, a)) ((theta, 𝟙 a) : (G, a) ⟶ (H, a)) := by
  apply Iso.ext
  change ((𝟙 (eta.app a ≫ theta.app a)) ▷ H.map (𝟙 a) ≫
    (eta.app a ≫ theta.app a) ◁ H.map₂ (λ_ (𝟙 a)).inv) ≫
      (evalMapComp ((eta, 𝟙 a) : (F, a) ⟶ (G, a))
        ((theta, 𝟙 a) : (G, a) ⟶ (H, a))).hom = _
  rw [Bicategory.id_whiskerRight, Category.id_comp]
  rfl

/-- The actual whole arrow comparison to the canonical point map. -/
def evaluationAtEvalMapIso (a : A) {F G : A ⥤ᵖ C} (eta : F ⟶ G) :
    (fixedEvaluation a).map eta ≅ (evaluationAt a).map eta :=
  whiskerLeftIso (eta.app a) (G.mapId a) ≪≫ ρ_ (eta.app a)

/-- Transport the original full fixed evaluator by its given arrow comparisons. -/
noncomputable def normalizedFixedEvaluation (a : A) : (A ⥤ᵖ C) ⥤ᵖ C :=
  copyHom (fixedEvaluation a) (fun eta => eta.app a)
    (fun eta => (evaluationAtEvalMapIso a eta).symm)

/-- The complete transported two-cell action is the original modification component. -/
theorem normalizedFixedEvaluation_map₂ (a : A) {F G : A ⥤ᵖ C}
    {eta theta : F ⟶ G} (Gamma : eta ⟶ theta) :
    (normalizedFixedEvaluation a).map₂ Gamma = Gamma.as.app a := by
  change ((ρ_ (eta.app a)).inv ≫ eta.app a ◁ (G.mapId a).inv) ≫
    ((Gamma.as.app a ▷ G.map (𝟙 a)) ≫ theta.app a ◁ G.map₂ (𝟙 (𝟙 a))) ≫
      ((theta.app a ◁ (G.mapId a).hom) ≫ (ρ_ (theta.app a)).hom) = Gamma.as.app a
  rw [G.map₂_id]
  simp only [Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc]
  rw [Bicategory.whisker_exchange_assoc (Gamma.as.app a) (G.mapId a).inv]
  simp only [← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp]
  rw [Bicategory.rightUnitor_naturality]
  simp only [Iso.inv_hom_id_assoc]

/-- The full original identity comparison becomes reflexive through the chosen frame. -/
theorem normalizedFixedEvaluation_mapId (a : A) (F : A ⥤ᵖ C) :
    (normalizedFixedEvaluation a).mapId F = Iso.refl (𝟙 (F.obj a)) := by
  apply Iso.ext
  change ((evaluationAtEvalMapIso a (𝟙 F)).symm ≪≫ (fixedEvaluation a).mapId F).hom = _
  rw [fixedEvaluation_mapId]
  change ((ρ_ (𝟙 (F.obj a))).inv ≫ (𝟙 (F.obj a)) ◁ (F.mapId a).inv) ≫
    ((λ_ (F.map (𝟙 a))).hom ≫ (F.mapId a).hom) = 𝟙 (𝟙 (F.obj a))
  simp only [Category.assoc]
  rw [Bicategory.leftUnitor_naturality_assoc, Bicategory.unitors_equal]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The complete compositor transports to the original reflexive point compositor. -/
theorem normalizedFixedEvaluation_mapComp (a : A) {F G H : A ⥤ᵖ C}
    (eta : F ⟶ G) (theta : G ⟶ H) :
    (normalizedFixedEvaluation a).mapComp eta theta =
      Iso.refl (eta.app a ≫ theta.app a) := by
  apply Iso.ext
  change ((evaluationAtEvalMapIso a (eta ≫ theta)).symm ≪≫
    (fixedEvaluation a).mapComp eta theta ≪≫
      (whiskerRightIso (evaluationAtEvalMapIso a eta) ((fixedEvaluation a).map theta) ≪≫
        whiskerLeftIso (eta.app a) (evaluationAtEvalMapIso a theta))).hom = _
  rw [fixedEvaluation_mapComp]
  change ((ρ_ (eta.app a ≫ theta.app a)).inv ≫
    (eta.app a ≫ theta.app a) ◁ (H.mapId a).inv) ≫
    (((eta.app a ≫ theta.app a) ◁ H.map₂ (λ_ (𝟙 a)).inv) ≫
      (evalMapComp ((eta, 𝟙 a) : (F, a) ⟶ (G, a))
        ((theta, 𝟙 a) : (G, a) ⟶ (H, a))).hom) ≫
    ((((eta.app a ◁ (G.mapId a).hom) ≫ (ρ_ (eta.app a)).hom) ▷
      (theta.app a ≫ H.map (𝟙 a))) ≫
      eta.app a ◁ ((theta.app a ◁ (H.mapId a).hom) ≫ (ρ_ (theta.app a)).hom)) = _
  dsimp only [evalMapComp, Iso.trans, Iso.symm, whiskerLeftIso, whiskerRightIso]
  simp only [theta.naturality_id_inv, H.map₂_leftUnitor_inv]
  dsimp only [Pseudofunctor.leftUnitorRHS, Iso.trans, Iso.symm,
    whiskerLeftIso, whiskerRightIso]
  bicat_normalize

/-- The entire canonical strict point pseudofunctor is the transported original binary evaluator. -/
theorem evaluationAt_toPseudofunctor_eq_normalizedFixedEvaluation (a : A) :
    (evaluationAt (C := C) a).toPseudofunctor = normalizedFixedEvaluation a := by
  symm
  let P : (A ⥤ᵖ C) ⥤ᵖ C := normalizedFixedEvaluation (C := C) a
  let Q : (A ⥤ᵖ C) ⥤ᵖ C := (evaluationAt (C := C) a).toPseudofunctor
  have hp : P.toPrelaxFunctor = Q.toPrelaxFunctor := by
    apply PrelaxFunctor.ext' (F₁ := P.toPrelaxFunctor) (F₂ := Q.toPrelaxFunctor) rfl
    · intro F G eta
      rfl
    · intro F G eta theta Gamma
      exact heq_of_eq (normalizedFixedEvaluation_map₂ a Gamma)
  apply Pseudofunctor.ext' (F₁ := P) (F₂ := Q) hp
  · intro F
    exact heq_of_eq (normalizedFixedEvaluation_mapId a F)
  · intro F G H eta theta
    exact heq_of_eq (normalizedFixedEvaluation_mapComp a eta theta)

#print axioms fixedEvaluation
#print axioms evaluationAtEvalMapIso
#print axioms normalizedFixedEvaluation
#print axioms normalizedFixedEvaluation_map₂
#print axioms normalizedFixedEvaluation_mapId
#print axioms normalizedFixedEvaluation_mapComp
#print axioms evaluationAt_toPseudofunctor_eq_normalizedFixedEvaluation

end CategoryTheory.Pseudofunctor
