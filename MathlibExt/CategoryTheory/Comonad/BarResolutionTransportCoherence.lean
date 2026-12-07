/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Comonad.BarResolutionTransport
public import Mathlib.CategoryTheory.Whiskering
import all MathlibExt.CategoryTheory.Comonad.BarResolutionTransport

/-! # Coherence of transport of augmented comonad resolutions -/

public noncomputable section

open CategoryTheory Opposite SimplicialObject.Augmented

namespace CategoryTheory.Comonad

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  (G : Comonad C) (H : Comonad D) (K : Comonad E) (F : C ⥤ D) (L : D ⥤ E)
  (α : G.toFunctor ⋙ F ≅ F ⋙ H.toFunctor) (β : H.toFunctor ⋙ L ≅ L ⋙ K.toFunctor)

local notation "horizontal" =>
  Iso.symm (Functor.associator (Comonad.toFunctor G) F L) ≪≫ Functor.isoWhiskerRight α L ≪≫
  Functor.associator F (Comonad.toFunctor H) L ≪≫ Functor.isoWhiskerLeft F β ≪≫
  Iso.symm (Functor.associator F L (Comonad.toFunctor K))

private lemma horizontal_app (X : C) :
    (horizontal).hom.app X = L.map (α.hom.app X) ≫ β.hom.app (F.obj X) := by
  change 𝟙 _ ≫ (L.map (α.hom.app X) ≫ 𝟙 _ ≫ β.hom.app (F.obj X) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

variable (cα : ∀ X, α.hom.app X ≫ H.ε.app (F.obj X) = F.map (G.ε.app X))
  (dα : ∀ X, F.map (G.δ.app X) ≫ α.hom.app (G.obj X) ≫ H.map (α.hom.app X) =
    α.hom.app X ≫ H.δ.app (F.obj X))
  (cβ : ∀ Y, β.hom.app Y ≫ K.ε.app (L.obj Y) = L.map (H.ε.app Y))
  (dβ : ∀ Y, L.map (H.δ.app Y) ≫ β.hom.app (H.obj Y) ≫ K.map (β.hom.app Y) =
    β.hom.app Y ≫ K.δ.app (L.obj Y))

include cα cβ in
private lemma horizontal_counit (X : C) :
    (horizontal).hom.app X ≫ K.ε.app ((F ⋙ L).obj X) = (F ⋙ L).map (G.ε.app X) := by
  rw [horizontal_app, Category.assoc]
  change L.map (α.hom.app X) ≫ (β.hom.app (F.obj X) ≫ K.ε.app (L.obj (F.obj X))) = _
  rw [cβ, ← L.map_comp, cα]
  rfl

include dα dβ in
private lemma horizontal_comult (X : C) :
    (F ⋙ L).map (G.δ.app X) ≫ (horizontal).hom.app (G.obj X) ≫ K.map ((horizontal).hom.app X) =
      (horizontal).hom.app X ≫ K.δ.app ((F ⋙ L).obj X) := by
  rw [horizontal_app, horizontal_app]
  have nat : L.map (H.map (α.hom.app X)) ≫ β.hom.app (H.obj (F.obj X)) =
      β.hom.app (F.obj (G.obj X)) ≫ K.map (L.map (α.hom.app X)) := β.hom.naturality _
  change L.map (F.map (G.δ.app X)) ≫
      (L.map (α.hom.app (G.obj X)) ≫ β.hom.app (F.obj (G.obj X))) ≫
      K.map (L.map (α.hom.app X) ≫ β.hom.app (F.obj X)) =
    (L.map (α.hom.app X) ≫ β.hom.app (F.obj X)) ≫ K.δ.app (L.obj (F.obj X))
  simp only [Functor.map_comp, Category.assoc, ← reassoc_of% nat]
  rw [← L.map_comp_assoc, ← L.map_comp_assoc, Category.assoc (F.map (G.δ.app X)),
    dα, L.map_comp, Category.assoc]
  exact congrArg (fun f ↦ L.map (α.hom.app X) ≫ f) (dβ (F.obj X))

private lemma power_horizontal (n : ℕ) (X : C) :
    (powerIso G K (F ⋙ L) (horizontal) n X).hom =
      L.map (powerIso G H F α n X).hom ≫ (powerIso H K L β n (F.obj X)).hom := by
  induction n generalizing X with
  | zero =>
    change 𝟙 _ = L.map (𝟙 _) ≫ 𝟙 _
    rw [Functor.map_id, Category.id_comp]
  | succ n ih =>
    rw [power_succ G K (F ⋙ L) (horizontal) n X, ih, horizontal_app,
      power_succ G H F α n X, power_succ H K L β n (F.obj X)]
    have nat := power_naturality H K L β n (α.hom.app X)
    simp only [Functor.map_comp, Category.assoc, ← reassoc_of% nat]

local notation "unitI[" G "]" =>
  Functor.rightUnitor (Comonad.toFunctor G) ≪≫ Iso.symm (Functor.leftUnitor (Comonad.toFunctor G))

private lemma unit_app (X : C) : unitI[G].hom.app X = 𝟙 (G.obj X) := Category.id_comp _

private lemma unit_counit (X : C) :
    unitI[G].hom.app X ≫ G.ε.app ((𝟭 C).obj X) = (𝟭 C).map (G.ε.app X) := by
  rw [unit_app]
  exact Category.id_comp _

private lemma unit_comult (X : C) :
    (𝟭 C).map (G.δ.app X) ≫ unitI[G].hom.app (G.obj X) ≫ G.map (unitI[G].hom.app X) =
      unitI[G].hom.app X ≫ G.δ.app ((𝟭 C).obj X) := by
  simp only [unit_app, Functor.id_map, Functor.map_id]
  change G.δ.app X ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ G.δ.app X
  simp only [Category.id_comp, Category.comp_id]

private lemma power_unit (n : ℕ) (X : C) :
    (powerIso G G (𝟭 C) unitI[G] n X).hom = 𝟙 _ := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    rw [power_succ, ih, unit_app]
    change 𝟙 _ ≫ (comonadPow G n).map (𝟙 (G.obj X)) = 𝟙 _
    rw [(comonadPow G n).map_id, Category.id_comp]

local notation "tr" => resolutionAugmentedTransportIso

include cα dα cβ dβ in
/-- The original augmented comparisons paste under horizontal composition and agree with
augmented whiskering's unit comparison for the identity intertwiner. -/
theorem resolutionAugmentedTransportIso_coherence (X : C) :
    ((tr G K (F ⋙ L) (horizontal) (by exact horizontal_counit G H K F L α β cα cβ)
          (by exact horizontal_comult G H K F L α β dα dβ)).hom.app X =
      (whiskeringObjCompIsoApp F L (resolutionAugmented G X)).hom ≫
        (whiskeringObj D E L).map ((tr G H F α cα dα).hom.app X) ≫
          (tr H K L β cβ dβ).hom.app (F.obj X)) ∧
    ((tr G G (𝟭 C) unitI[G] (by exact unit_counit G) (by exact unit_comult G)).hom.app X =
      (whiskeringObjIdIsoApp (resolutionAugmented G X)).hom) := by
  constructor
  · apply SimplicialObject.Augmented.hom_ext
    · apply NatTrans.ext
      funext d
      obtain ⟨⟨n⟩⟩ := d
      change (powerIso G K (F ⋙ L) (horizontal) (n + 1) X).hom =
        𝟙 _ ≫ L.map (powerIso G H F α (n + 1) X).hom ≫
          (powerIso H K L β (n + 1) (F.obj X)).hom
      rw [Category.id_comp]
      exact power_horizontal G H K F L α β (n + 1) X
    · change 𝟙 _ = 𝟙 _ ≫ L.map (𝟙 _) ≫ 𝟙 _
      rw [Functor.map_id, Category.id_comp, Category.id_comp]
  · apply SimplicialObject.Augmented.hom_ext
    · apply NatTrans.ext
      funext d
      obtain ⟨⟨n⟩⟩ := d
      exact power_unit G (n + 1) X
    · rfl

end CategoryTheory.Comonad
