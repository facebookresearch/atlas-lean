/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.NativeRealizationAssociativity
public import MathlibExt.AlgebraicTopology.SimplicialSet.DerivedNativeRealizationBifunctor

/-!
# Associativity on native chosen realization representatives

The two parenthesizations have different outer replacement objects. Compare each with the
corresponding realized tensor of the three fixed replacements using its actual outer and
inner counits. The diagram associator then compares the two endpoints. At the original
pair of diagrams, the binary localized lift is read using its two factorization isomorphisms.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

universe w wκ uH vH uD vD

open CategoryTheory Limits MorphismProperty MonoidalCategory HomotopicalAlgebra
open SSet.RealizationDiagonalGenerators (realization scalar comparison_natural)

namespace SSet.DerivedNativeRealizationTensor

variable [ModelCategory SSet.{w}]
  {κ : Cardinal.{wκ}} [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
  (d : CofibrantGenerationData SSet.{w} κ)

local notation "R" => SimplicialObject.reedyStructure
local notation "Q" =>
  @CofibrantReplacementData.Q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "q" =>
  @CofibrantReplacementData.q _ _ (ReedyModel.generatedModelCategory R d) (replacement d)
local notation "c" => SSet.RealizationDiagonalGenerators.comparison

/-- The actual left intermediate tensor counit after realization. -/
def leftBridge (A B C : SimplicialObject SSet.{w}) :
    realization.obj ((Q).obj ((Q).obj (A ⊗ B) ⊗ C)) ⟶ realization.obj ((A ⊗ B) ⊗ C) :=
  realization.map ((q).app ((Q).obj (A ⊗ B) ⊗ C) ≫ ((q).app (A ⊗ B) ▷ C))

/-- The actual right intermediate tensor counit after realization. -/
def rightBridge (A B C : SimplicialObject SSet.{w}) :
    realization.obj ((Q).obj (A ⊗ (Q).obj (B ⊗ C))) ⟶ realization.obj (A ⊗ (B ⊗ C)) :=
  realization.map ((q).app (A ⊗ (Q).obj (B ⊗ C)) ≫ (A ◁ (q).app (B ⊗ C)))

/-- The left iterate of the original chosen replacement comparison factors through its counits. -/
theorem leftRoute_eq (X Y Z : SimplicialObject SSet.{w}) :
    comparison d ((Q).obj X ⊗ (Q).obj Y) Z ≫ (comparison d X Y ▷ realization.obj ((Q).obj Z)) =
      leftBridge d ((Q).obj X) ((Q).obj Y) ((Q).obj Z) ≫
        c ((Q).obj X ⊗ (Q).obj Y) ((Q).obj Z) ≫
          (c ((Q).obj X) ((Q).obj Y) ▷ realization.obj ((Q).obj Z)) := by
  let A := (Q).obj X
  let B := (Q).obj Y
  let C := (Q).obj Z
  have h := comparison_natural ((q).app (A ⊗ B)) (𝟙 C)
  rw [realization.map_id C, tensorHom_id, tensorHom_id] at h
  change realization.map ((q).app ((Q).obj (A ⊗ B) ⊗ C)) ≫
    c ((Q).obj (A ⊗ B)) C ≫
      ((realization.map ((q).app (A ⊗ B)) ≫ c A B) ▷ realization.obj C) = _
  rw [leftBridge, Functor.map_comp, comp_whiskerRight, Category.assoc]
  change realization.map ((q).app ((Q).obj (A ⊗ B) ⊗ C)) ≫
      c ((Q).obj (A ⊗ B)) C ≫
      (realization.map ((q).app (A ⊗ B)) ▷ realization.obj C) ≫
      (c A B ▷ realization.obj C) =
    realization.map ((q).app ((Q).obj (A ⊗ B) ⊗ C)) ≫
      realization.map ((q).app (A ⊗ B) ▷ C) ≫ c (A ⊗ B) C ≫ (c A B ▷ realization.obj C)
  simpa only [Category.assoc, Functor.id_obj] using congrArg
    (fun k => realization.map ((q).app ((Q).obj (A ⊗ B) ⊗ C)) ≫
      k ≫ (c A B ▷ realization.obj C)) h.symm

/-- The right iterate of the original chosen replacement comparison factors through its counits. -/
theorem rightRoute_eq (X Y Z : SimplicialObject SSet.{w}) :
    comparison d X ((Q).obj Y ⊗ (Q).obj Z) ≫ (realization.obj ((Q).obj X) ◁ comparison d Y Z) =
      rightBridge d ((Q).obj X) ((Q).obj Y) ((Q).obj Z) ≫
        c ((Q).obj X) ((Q).obj Y ⊗ (Q).obj Z) ≫
          (realization.obj ((Q).obj X) ◁ c ((Q).obj Y) ((Q).obj Z)) := by
  let A := (Q).obj X
  let B := (Q).obj Y
  let C := (Q).obj Z
  have h := comparison_natural (𝟙 A) ((q).app (B ⊗ C))
  rw [realization.map_id A, id_tensorHom, id_tensorHom] at h
  change realization.map ((q).app (A ⊗ (Q).obj (B ⊗ C))) ≫
    c A ((Q).obj (B ⊗ C)) ≫
      (realization.obj A ◁ (realization.map ((q).app (B ⊗ C)) ≫ c B C)) = _
  rw [rightBridge, Functor.map_comp, whiskerLeft_comp, Category.assoc]
  change realization.map ((q).app (A ⊗ (Q).obj (B ⊗ C))) ≫
      c A ((Q).obj (B ⊗ C)) ≫
      (realization.obj A ◁ realization.map ((q).app (B ⊗ C))) ≫
      (realization.obj A ◁ c B C) =
    realization.map ((q).app (A ⊗ (Q).obj (B ⊗ C))) ≫
      realization.map (A ◁ (q).app (B ⊗ C)) ≫ c A (B ⊗ C) ≫ (realization.obj A ◁ c B C)
  simpa only [Category.assoc, Functor.id_obj] using congrArg
    (fun k => realization.map ((q).app (A ⊗ (Q).obj (B ⊗ C))) ≫
      k ≫ (realization.obj A ◁ c B C)) h.symm

variable {U : SSet.{w}ᵒᵖ ⥤ SSet.{w} ⥤ SSet.{w}} (tc : scalar.{w} ⊣₂ U)
  {L : SSet.{w} → SSet.{w} ⥤ SSet.{w}ᵒᵖ} (sk : ∀ X, L X ⊣ U.flip.obj X)
  (cof_cof : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → cofibrations SSet.{w} i →
      cofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (cof_triv : ∀ ⦃K K' : SSet.{w}⦄ (k : K ⟶ K') ⦃A B : SSet.{w}⦄ (i : A ⟶ B),
    Mono k → trivialCofibrations SSet.{w} i →
      trivialCofibrations SSet.{w} (Functor.PushoutObjObj.ofHasPushout scalar k i).ι)
  (hcof : cofibrations SSet.{w} = monomorphisms SSet.{w})

include hcof in
/-- All native coefficients are cofibrant when the coefficient cofibrations are the monos. -/
theorem coefficient_cofibrant (X : SSet.{w}) : IsCofibrant X := by
  rw [isCofibrant_iff, cofibration_iff, hcof]
  let _ : ∀ j, Mono ((initial.to X).app j) := fun j => by
    have h := initialIsInitial.isInitialObj ((evaluation SimplexCategoryᵒᵖ (Type w)).obj j)
      (⊥_ SSet.{w})
    have hempty := (Types.initial_iff_empty _).mp ⟨h⟩
    apply (mono_iff_injective _).2
    intro x
    exact (hempty.false x).elim
  exact NatTrans.mono_of_mono_app _

include d tc sk cof_cof cof_triv hcof in
/-- A tensor of two pointwise weak maps is sent to a weak map by native realization. -/
theorem realization_tensor_map_weak {A A' B B' : SimplicialObject SSet.{w}}
    (f : A ⟶ A') (g : B ⟶ B') (hf : diagramWeak f) (hg : diagramWeak g) :
    WeakEquivalence (realization.map (f ⊗ₘ g)) := by
  exact CotensorResolution.realization_map_weak d tc sk
    (fun {_ _} k {_ _} i hk hi => cof_cof k i hk hi)
    (fun {_ _} k {_ _} i hk hi => cof_triv k i hk hi) (f ⊗ₘ g)
    (fun j => tensor_mem_weakEquivalences tc cof_cof cof_triv hcof _ _ (hf j) (hg j)
      (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _)
      (coefficient_cofibrant hcof _) (coefficient_cofibrant hcof _))
    (isReedyCofibrant d hcof _) (isReedyCofibrant d hcof _)

/-- The counit in the chosen Reedy model is weak in each original diagram degree. -/
theorem counit_diagramWeak (X : SimplicialObject SSet.{w}) : diagramWeak ((q).app X) := by
  let _ := ReedyModel.generatedModelCategory R d
  exact ((replacement d).q_trivialFibration X).2

include tc sk cof_cof cof_triv hcof in
/-- Both actual left counits give a weak bridge after realization. -/
theorem leftBridge_weak (A B C : SimplicialObject SSet.{w}) :
    WeakEquivalence (leftBridge d A B C) := by
  rw [leftBridge, Functor.map_comp]
  let _ := realization_counit_weak d tc sk cof_cof cof_triv hcof ((Q).obj (A ⊗ B) ⊗ C)
  have h := realization_tensor_map_weak d tc sk cof_cof cof_triv hcof
    ((q).app (A ⊗ B)) (𝟙 C) (counit_diagramWeak d (A ⊗ B)) (diagramWeak.id_mem C)
  rw [tensorHom_id] at h
  let _ := h
  infer_instance

include tc sk cof_cof cof_triv hcof in
/-- Both actual right counits give a weak bridge after realization. -/
theorem rightBridge_weak (A B C : SimplicialObject SSet.{w}) :
    WeakEquivalence (rightBridge d A B C) := by
  rw [rightBridge, Functor.map_comp]
  let _ := realization_counit_weak d tc sk cof_cof cof_triv hcof (A ⊗ (Q).obj (B ⊗ C))
  have h := realization_tensor_map_weak d tc sk cof_cof cof_triv hcof
    (𝟙 A) ((q).app (B ⊗ C)) (diagramWeak.id_mem A) (counit_diagramWeak d (B ⊗ C))
  rw [id_tensorHom] at h
  let _ := h
  infer_instance

variable {H : Type uH} [Category.{vH} H] (loc : SSet.{w} ⥤ H)
  [loc.IsLocalization (weakEquivalences SSet.{w})]

/-- The left bridge, inverted in the chosen coefficient localization. -/
def leftBridgeIso (A B C : SimplicialObject SSet.{w}) :
    loc.obj (realization.obj ((Q).obj ((Q).obj (A ⊗ B) ⊗ C))) ≅
      loc.obj (realization.obj ((A ⊗ B) ⊗ C)) :=
  Localization.isoOfHom loc (weakEquivalences SSet.{w}) (leftBridge d A B C)
    ((weakEquivalence_iff _).mp (leftBridge_weak d tc sk cof_cof cof_triv hcof A B C))

/-- The right bridge, inverted in the chosen coefficient localization. -/
def rightBridgeIso (A B C : SimplicialObject SSet.{w}) :
    loc.obj (realization.obj ((Q).obj (A ⊗ (Q).obj (B ⊗ C)))) ≅
      loc.obj (realization.obj (A ⊗ (B ⊗ C))) :=
  Localization.isoOfHom loc (weakEquivalences SSet.{w}) (rightBridge d A B C)
    ((weakEquivalence_iff _).mp (rightBridge_weak d tc sk cof_cof cof_triv hcof A B C))

variable {D : Type uD} [Category.{vD} D] (dl : SimplicialObject SSet.{w} ⥤ D)
  [dl.IsLocalization diagramWeak]

/-- Read the exact descended component between the original objects using both lift isos. -/
def onOriginal (X Y : SimplicialObject SSet.{w}) : (sourceComposite d loc).obj (X, Y) ⟶
    (targetComposite d loc).obj (X, Y) :=
  (Localization.fac (sourceComposite d loc)
      (sourceComposite_inverts d tc sk cof_cof cof_triv hcof loc) (dl.prod dl)).inv.app (X, Y) ≫
  (descendedComparison d tc sk cof_cof cof_triv hcof loc dl).hom.app (dl.obj X, dl.obj Y) ≫
  (Localization.fac (targetComposite d loc)
      (targetComposite_inverts d tc sk cof_cof cof_triv hcof loc) (dl.prod dl)).hom.app (X, Y)

/-- In the original charts the descended component is the image of the actual chosen comparison. -/
theorem onOriginal_eq (X Y : SimplicialObject SSet.{w}) :
    onOriginal d tc sk cof_cof cof_triv hcof loc dl X Y = loc.map (comparison d X Y) := by
  rw [onOriginal, descendedComparison_hom_app]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- The two nested comparisons on three chosen replacements agree after their respective
counit bridges and the native associators. The two outer maps are the actual descended
components expressed in the original charts; the tensor of the inner map is taken before
localizing, not in an assumed monoidal structure on the localization. -/
theorem triple_associativity (X Y Z : SimplicialObject SSet.{w}) :
    let A := (Q).obj X
    let B := (Q).obj Y
    let C := (Q).obj Z
    (leftBridgeIso d tc sk cof_cof cof_triv hcof loc A B C).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof loc dl (A ⊗ B) Z ≫
      loc.map (comparison d X Y ▷ realization.obj C) ≫
      loc.map (α_ (realization.obj A) (realization.obj B) (realization.obj C)).hom =
    loc.map (realization.map (α_ A B C).hom) ≫
      (rightBridgeIso d tc sk cof_cof cof_triv hcof loc A B C).inv ≫
      onOriginal d tc sk cof_cof cof_triv hcof loc dl X (B ⊗ C) ≫
      loc.map (realization.obj A ◁ comparison d Y Z) := by
  let A := (Q).obj X
  let B := (Q).obj Y
  let C := (Q).obj Z
  let el := leftBridgeIso d tc sk cof_cof cof_triv hcof loc A B C
  let er := rightBridgeIso d tc sk cof_cof cof_triv hcof loc A B C
  have hl : el.inv ≫ loc.map (comparison d (A ⊗ B) Z) ≫
      loc.map (comparison d X Y ▷ realization.obj C) =
      loc.map (c (A ⊗ B) C) ≫ loc.map (c A B ▷ realization.obj C) := by
    calc
      _ = el.inv ≫ loc.map (comparison d (A ⊗ B) Z ≫
          (comparison d X Y ▷ realization.obj C)) := by rw [loc.map_comp]
      _ = el.inv ≫ loc.map (leftBridge d A B C ≫ c (A ⊗ B) C ≫
          (c A B ▷ realization.obj C)) :=
        congrArg (fun k => el.inv ≫ loc.map k) (leftRoute_eq d X Y Z)
      _ = el.inv ≫ el.hom ≫ loc.map (c (A ⊗ B) C ≫ (c A B ▷ realization.obj C)) := by
        rw [loc.map_comp]
        rfl
      _ = _ := by rw [Iso.inv_hom_id_assoc, loc.map_comp]
  have hr : er.inv ≫ loc.map (comparison d X (B ⊗ C)) ≫
      loc.map (realization.obj A ◁ comparison d Y Z) =
      loc.map (c A (B ⊗ C)) ≫ loc.map (realization.obj A ◁ c B C) := by
    calc
      _ = er.inv ≫ loc.map (comparison d X (B ⊗ C) ≫
          (realization.obj A ◁ comparison d Y Z)) := by rw [loc.map_comp]
      _ = er.inv ≫ loc.map (rightBridge d A B C ≫ c A (B ⊗ C) ≫
          (realization.obj A ◁ c B C)) :=
        congrArg (fun k => er.inv ≫ loc.map k) (rightRoute_eq d X Y Z)
      _ = er.inv ≫ er.hom ≫ loc.map (c A (B ⊗ C) ≫ (realization.obj A ◁ c B C)) := by
        rw [loc.map_comp]
        rfl
      _ = _ := by rw [Iso.inv_hom_id_assoc, loc.map_comp]
  dsimp only
  rw [onOriginal_eq, onOriginal_eq]
  change el.inv ≫ loc.map (comparison d (A ⊗ B) Z) ≫
      loc.map (comparison d X Y ▷ realization.obj C) ≫ _ =
    loc.map (realization.map (α_ A B C).hom) ≫ er.inv ≫ loc.map (comparison d X (B ⊗ C)) ≫
      loc.map (realization.obj A ◁ comparison d Y Z)
  let a := loc.map (α_ (realization.obj A) (realization.obj B) (realization.obj C)).hom
  let b := loc.map (realization.map (α_ A B C).hom)
  calc
    _ = (el.inv ≫ loc.map (comparison d (A ⊗ B) Z) ≫
          loc.map (comparison d X Y ▷ realization.obj C)) ≫ a := by
      exact (congrArg (fun z => el.inv ≫ z) (Category.assoc _ _ _)).symm.trans
        (Category.assoc _ _ _).symm
    _ = (loc.map (c (A ⊗ B) C) ≫ loc.map (c A B ▷ realization.obj C)) ≫ a :=
      congrArg (fun z => z ≫ a) hl
    _ = b ≫ (loc.map (c A (B ⊗ C)) ≫ loc.map (realization.obj A ◁ c B C)) := by
      rw [Category.assoc]
      simpa only [Functor.map_comp] using congrArg (fun f => loc.map f)
        (SSet.RealizationDiagonalGenerators.comparison_associativity A B C)
    _ = _ := congrArg (fun z => b ≫ z) hr.symm

end SSet.DerivedNativeRealizationTensor
