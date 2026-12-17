/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-! # Countable subobject intersections and unions under exact functors

The intersection cone is constructed from the original subobject arrows.
Preserving its countable wide-pullback shape transports the intersection.
The union is the native image of the coproduct of the original arrows;
preserving that coproduct and the native finite image comparison transports
the union. No identification of a union with an ascending colimit is assumed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.Subobject

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [LocallySmall.{vC} C] [WellPowered.{vC} C] [HasWidePullbacks.{vC} C]
  [HasCoproducts.{vC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  [LocallySmall.{vD} D] [WellPowered.{vD} D] [HasWidePullbacks.{vD} D]
  [HasCoproducts.{vD} D]
  (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local instance {X Y : C} (f : X ⟶ Y) [Mono f] : Mono (F.map f) :=
  preserves_mono_of_preservesLimit F f

/-- Apply the functor to the actual original subobject arrow. -/
def mapByFunctor {X : C} (A : Subobject X) : Subobject (F.obj X) :=
  Subobject.mk (F.map A.arrow)

/-- Original subobject inclusions map to actual inclusions of their mapped arrows. -/
theorem mapByFunctor_mono {X : C} {A B : Subobject X} (h : A ≤ B) :
    mapByFunctor F A ≤ mapByFunctor F B :=
  Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE A B h))
    (by rw [← F.map_comp, Subobject.ofLE_arrow])

/-- The mapped original image is the native image of the actual mapped morphism. -/
theorem mapByFunctor_image {X Y : C} (f : X ⟶ Y) :
    mapByFunctor F (imageSubobject f) = imageSubobject (F.map f) := by
  change Subobject.mk (F.map (imageSubobject f).arrow) =
    Subobject.mk (image.ι (F.map f))
  refine Subobject.mk_eq_mk_of_comm _ _
    (F.mapIso (imageSubobjectIso f) ≪≫ (PreservesImage.iso F f).symm) ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    PreservesImage.inv_comp_image_ι_map, ← F.map_comp, imageSubobject_arrow]

/-- An actual morphism factors through a countable intersection when it factors through each arm. -/
theorem factors_iInf_of_factors {X Y : C} (A : ℕ → Subobject Y) (f : X ⟶ Y)
    (h : ∀ i, (A i).Factors f) : (⨅ i, A i).Factors f := by
  have hImage : (imageSubobject f).Factors f :=
    (Subobject.factors_iff _ _).2
      ⟨factorThruImageSubobject f, imageSubobject_arrow_comp f⟩
  apply Subobject.factors_of_le f _ hImage
  apply le_iInf
  intro i
  exact imageSubobject_le f ((A i).factorThru f (h i))
    ((A i).factorThru_arrow f (h i))

/-- The original intersection has its original inclusions as a countable wide-pullback cone. -/
def countableInfCone {X : C} (A : ℕ → Subobject X) :
    WidePullbackCone (fun i => (A i).arrow) :=
  WidePullbackCone.mk (⨅ i, A i).arrow
    (fun i => Subobject.ofLE _ _ (iInf_le A i))
    (fun i => Subobject.ofLE_arrow _)

/-- The actual countable intersection cone is limiting. -/
def countableInfIsLimit {X : C} (A : ℕ → Subobject X) :
    IsLimit (countableInfCone A) := by
  let lift := fun t : WidePullbackCone (fun i => (A i).arrow) =>
    (⨅ i, A i).factorThru t.base
      (factors_iInf_of_factors A t.base
        (fun i => (Subobject.factors_iff _ _).2 ⟨t.π i, t.condition i⟩))
  refine WidePullbackCone.IsLimit.mk (countableInfCone A) lift ?_ ?_ ?_
  · intro t
    change (⨅ i, A i).factorThru t.base _ ≫ (⨅ i, A i).arrow = t.base
    exact Subobject.factorThru_arrow _ _ _
  · intro t i
    apply (cancel_mono (A i).arrow).1
    change ((⨅ i, A i).factorThru t.base _ ≫
      Subobject.ofLE _ _ (iInf_le A i)) ≫ (A i).arrow = t.π i ≫ (A i).arrow
    rw [Category.assoc, Subobject.ofLE_arrow, Subobject.factorThru_arrow]
    exact (t.condition i).symm
  · intro t m hb hp
    apply (cancel_mono (⨅ i, A i).arrow).1
    change m ≫ (⨅ i, A i).arrow =
      (⨅ i, A i).factorThru t.base _ ≫ (⨅ i, A i).arrow
    rw [Subobject.factorThru_arrow]
    exact hb

/-- Preserving the countable wide-pullback shape preserves the original intersection subobject. -/
theorem mapByFunctor_iInf [PreservesLimitsOfShape (WidePullbackShape ℕ) F]
    {X : C} (A : ℕ → Subobject X) :
    mapByFunctor F (⨅ i, A i) = ⨅ i, mapByFunctor F (A i) := by
  apply le_antisymm
  · exact le_iInf (fun i => mapByFunctor_mono F (iInf_le A i))
  · let B : Subobject (F.obj X) := ⨅ i, mapByFunctor F (A i)
    let t : Cone
        (WidePullbackShape.wideCospan X (fun i : ℕ => (A i : C))
          (fun i => (A i).arrow) ⋙ F) :=
      WidePullbackShape.mkCone B.arrow
        (fun i => Subobject.ofLEMk B (F.map (A i).arrow)
          (iInf_le (fun j => mapByFunctor F (A j)) i))
        (fun i => Subobject.ofLEMk_comp _)
    let hm := isLimitOfPreserves F (countableInfIsLimit A)
    have hf : hm.lift t ≫ F.map (⨅ i, A i).arrow = B.arrow := by
      exact hm.fac t none
    have hl : Subobject.mk B.arrow ≤ Subobject.mk (F.map (⨅ i, A i).arrow) :=
      Subobject.mk_le_mk_of_comm (hm.lift t) hf
    simpa only [Subobject.mk_arrow, mapByFunctor] using hl

/-- A countable union of original monomorphisms is the native image of their coproduct map. -/
theorem iSup_mk_eq_image_sigmaDesc {X : C} {Y : ℕ → C}
    (g : ∀ i, Y i ⟶ X) [∀ i, Mono (g i)] [HasCoproduct Y] :
    (⨆ i, Subobject.mk (g i)) = imageSubobject (Sigma.desc g) := by
  apply le_antisymm
  · apply iSup_le
    intro i
    simpa only [Sigma.ι_desc, imageSubobject_mono] using
      imageSubobject_comp_le (Sigma.ι Y i) (Sigma.desc g)
  · let B : Subobject X := ⨆ i, Subobject.mk (g i)
    have hf : ∀ i, B.Factors (g i) := fun i =>
      Subobject.factors_of_le (g i) (le_iSup (fun j => Subobject.mk (g j)) i)
        (Subobject.mk_factors_self (g i))
    apply imageSubobject_le (Sigma.desc g) (Sigma.desc (fun i => B.factorThru (g i) (hf i)))
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_desc_assoc, Subobject.factorThru_arrow, Sigma.ι_desc]

/-- Preserving the original countable coproduct and finite images preserves the original union. -/
theorem mapByFunctor_iSup [HasColimitsOfShape (Discrete ℕ) C]
    [HasColimitsOfShape (Discrete ℕ) D] [PreservesColimitsOfShape (Discrete ℕ) F]
    {X : C} (A : ℕ → Subobject X) :
    mapByFunctor F (⨆ i, A i) = ⨆ i, mapByFunctor F (A i) := by
  have hC : (⨆ i, A i) = imageSubobject (Sigma.desc (fun i => (A i).arrow)) := by
    simpa only [Subobject.mk_arrow] using
      iSup_mk_eq_image_sigmaDesc (fun i => (A i).arrow)
  have hD : (⨆ i, mapByFunctor F (A i)) =
      imageSubobject (Sigma.desc (fun i => F.map (A i).arrow)) := by
    simpa only [mapByFunctor] using
      iSup_mk_eq_image_sigmaDesc (fun i => F.map (A i).arrow)
  rw [hC, mapByFunctor_image, hD]
  calc
    imageSubobject (F.map (Sigma.desc (fun i => (A i).arrow))) =
        imageSubobject (sigmaComparison F (fun i => (A i : C)) ≫
          F.map (Sigma.desc (fun i => (A i).arrow))) :=
      (imageSubobject_iso_comp _ _).symm
    _ = imageSubobject (Sigma.desc (fun i => F.map (A i).arrow)) :=
      congrArg imageSubobject
        (sigmaComparison_map_desc F (fun i => (A i : C)) X (fun i => (A i).arrow))

end CategoryTheory.Subobject

