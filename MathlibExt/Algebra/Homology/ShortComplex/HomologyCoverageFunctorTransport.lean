/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.HomologyMonicDetection
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
public import Mathlib.CategoryTheory.Functor.EpiMono

/-!
# Exact-functor transport of cycle coverage and opcycle detection

An exact additive functor transports the original cycle-boundary cover and
opcycle-detection map through native cycle, opcycle and binary-biproduct
isomorphisms. The original boundary, outgoing map and homology projection
satisfy their actual comparison equations.

Consequently the sharp epic and monic criteria pass to the mapped short
complexes. Faithfulness is required only for the reflection statements.
The categories need only be preadditive, the source short complexes must
have homology, and only the displayed binary biproducts are assumed.
The mapped biproducts exist by native preservation and the cycle/opcycle
isomorphisms; their choices remain explicit in the comparison laws.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

private theorem exact_preservesMonomorphisms : H.PreservesMonomorphisms where
  preserves {X} {Y} f := by
    apply PullbackCone.mono_of_isLimitMkIdId
    simpa only [Functor.map_id] using
      isLimitPullbackConeMapOfIsLimit H
        (rfl : (𝟙 X) ≫ f = (𝟙 X) ≫ f) (PullbackCone.isLimitMkIdId f)

private theorem exact_preservesEpimorphisms : H.PreservesEpimorphisms where
  preserves {X} {Y} f := by
    apply PushoutCocone.epi_of_isColimitMkIdId
    simpa only [Functor.map_id] using
      isColimitPushoutCoconeMapOfIsColimit H
        (rfl : f ≫ (𝟙 Y) = f ≫ (𝟙 Y)) (PushoutCocone.isColimitMkIdId f)

attribute [local instance] exact_preservesMonomorphisms exact_preservesEpimorphisms

variable {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]

/-- The native cycle comparison retains the original incoming boundary map. -/
@[reassoc]
theorem toCycles_mapCyclesIso_hom :
    (S.map H).toCycles ≫ (S.mapCyclesIso H).hom = H.map S.toCycles := by
  letI : Mono (H.map S.iCycles) :=
    inferInstanceAs (Mono (S.leftHomologyData.map H).i)
  apply (cancel_mono (H.map S.iCycles)).1
  simp only [Category.assoc, mapCyclesIso_hom_iCycles, toCycles_i,
    ← H.map_comp, map_f]

/-- The native opcycle comparison retains the original cokernel projection. -/
@[reassoc]
theorem pOpcycles_mapOpcyclesIso_hom :
    (S.map H).pOpcycles ≫ (S.mapOpcyclesIso H).hom = H.map S.pOpcycles := by
  simpa only [mapOpcyclesIso, RightHomologyData.map_p] using
    (S.rightHomologyData.map H).pOpcycles_comp_opcyclesIso_hom

/-- The native opcycle comparison retains the original outgoing map. -/
@[reassoc]
theorem mapOpcyclesIso_hom_fromOpcycles :
    (S.mapOpcyclesIso H).hom ≫ H.map S.fromOpcycles = (S.map H).fromOpcycles := by
  apply (cancel_epi (S.map H).pOpcycles).1
  rw [← Category.assoc, pOpcycles_mapOpcyclesIso_hom, ← H.map_comp,
    p_fromOpcycles, p_fromOpcycles, map_g]

/-- The native cycle and homology isomorphisms retain the original projection
from cycles to homology. -/
@[reassoc]
theorem homologyπ_mapHomologyIso_hom :
    (S.map H).homologyπ ≫ (S.mapHomologyIso H).hom =
      (S.mapCyclesIso H).hom ≫ H.map S.homologyπ := by
  let h := S.homologyData.left
  rw [h.mapHomologyIso_eq H, h.mapCyclesIso_eq H]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
    (h.map H).homologyπ_comp_homologyIso_hom_assoc, LeftHomologyData.map_π]
  rw [← H.map_comp, h.π_comp_homologyIso_inv, H.map_comp]

section Coverage

variable [HasBinaryBiproduct S.cycles T.X₁]
  [HasBinaryBiproduct (S.map H).cycles (T.map H).X₁]

/-- The mapped cover is the image of the original cover, through the native
cycle and biproduct comparisons. Both original summands are retained. -/
@[reassoc]
theorem homologyCycleBoundaryCover_map (φ : S ⟶ T) :
    (biprod.mapIso (S.mapCyclesIso H) (Iso.refl (H.obj T.X₁))).hom ≫
        (H.mapBiprod S.cycles T.X₁).inv ≫ H.map (homologyCycleBoundaryCover φ) =
      homologyCycleBoundaryCover (H.mapShortComplex.map φ) ≫
        (T.mapCyclesIso H).hom := by
  change biprod.map (S.mapCyclesIso H).hom (𝟙 _) ≫
      (H.mapBiprod S.cycles T.X₁).inv ≫ H.map (homologyCycleBoundaryCover φ) = _
  apply biprod.hom_ext'
  · simp only [Category.assoc, homologyCycleBoundaryCover,
      biprod.mapBiprod_inv_map_desc, biprod.inl_map_assoc, biprod.inl_desc_assoc]
    exact (mapCyclesIso_hom_naturality φ H).symm
  · simp only [Category.assoc, homologyCycleBoundaryCover,
      biprod.mapBiprod_inv_map_desc, biprod.inr_map_assoc, biprod.inr_desc_assoc,
      Category.id_comp]
    exact (toCycles_mapCyclesIso_hom H (S := T)).symm

/-- Epicity of the mapped cover is exactly epicity of the functor's image of
the original cover. This statement needs no faithfulness. -/
theorem epi_cycleBoundaryCover_map_iff (φ : S ⟶ T) :
    Epi (homologyCycleBoundaryCover (H.mapShortComplex.map φ)) ↔
      Epi (H.map (homologyCycleBoundaryCover φ)) := by
  calc
    _ ↔ Epi (homologyCycleBoundaryCover (H.mapShortComplex.map φ) ≫
        (T.mapCyclesIso H).hom) := by rw [epi_comp_iff_of_isIso]
    _ ↔ Epi ((biprod.mapIso (S.mapCyclesIso H) (Iso.refl (H.obj T.X₁))).hom ≫
        (H.mapBiprod S.cycles T.X₁).inv ≫ H.map (homologyCycleBoundaryCover φ)) := by
      rw [homologyCycleBoundaryCover_map]
    _ ↔ _ := by rw [epi_comp_iff_of_epi, epi_comp_iff_of_epi]

/-- The sharp criterion for the mapped homology map is the epicity of the
functor's image of the original joint-cycle and boundary cover. -/
theorem epi_homologyMap_map_iff_epi_image_cycleBoundaryCover (φ : S ⟶ T) :
    Epi (homologyMap (H.mapShortComplex.map φ)) ↔
      Epi (H.map (homologyCycleBoundaryCover φ)) :=
  (epi_homologyMap_iff_epi_cycleBoundaryCover (H.mapShortComplex.map φ)).trans
    (epi_cycleBoundaryCover_map_iff H φ)

/-- An exact additive functor preserves coverage by the original source
cycles and target boundaries, and hence the sharp epic-homology criterion. -/
theorem epi_cycleBoundaryCover_map (φ : S ⟶ T)
    (h : Epi (homologyCycleBoundaryCover φ)) :
    Epi (homologyCycleBoundaryCover (H.mapShortComplex.map φ)) := by
  apply (epi_cycleBoundaryCover_map_iff H φ).2
  letI := h
  infer_instance

/-- A faithful exact additive functor also reflects the original sharp
cycle-boundary coverage criterion. -/
theorem epi_cycleBoundaryCover_map_iff_of_faithful [H.Faithful] (φ : S ⟶ T) :
    Epi (homologyCycleBoundaryCover (H.mapShortComplex.map φ)) ↔
      Epi (homologyCycleBoundaryCover φ) :=
  (epi_cycleBoundaryCover_map_iff H φ).trans (H.epi_map_iff_epi _)

end Coverage

section Detection

variable [HasBinaryBiproduct T.opcycles S.X₃]
  [HasBinaryBiproduct (T.map H).opcycles (S.map H).X₃]

/-- The mapped detection map is the image of the original detection map,
through the native opcycle and biproduct comparisons. -/
@[reassoc]
theorem homologyOpcycleDetection_map (φ : S ⟶ T) :
    homologyOpcycleDetection (H.mapShortComplex.map φ) ≫
        (biprod.mapIso (T.mapOpcyclesIso H) (Iso.refl (H.obj S.X₃))).hom =
      (S.mapOpcyclesIso H).hom ≫ H.map (homologyOpcycleDetection φ) ≫
        (H.mapBiprod T.opcycles S.X₃).hom := by
  change homologyOpcycleDetection (H.mapShortComplex.map φ) ≫
      biprod.map (T.mapOpcyclesIso H).hom (𝟙 _) = _
  apply biprod.hom_ext
  · simp only [Category.assoc, homologyOpcycleDetection,
      biprod.map_lift_mapBiprod, biprod.map_fst, biprod.lift_fst_assoc,
      biprod.lift_fst]
    exact mapOpcyclesIso_hom_naturality φ H
  · simp only [Category.assoc, homologyOpcycleDetection,
      biprod.map_lift_mapBiprod, biprod.map_snd, biprod.lift_snd_assoc,
      biprod.lift_snd, Category.comp_id]
    exact (mapOpcyclesIso_hom_fromOpcycles H (S := S)).symm

/-- Monicity of the mapped detection map is exactly monicity of the functor's
image of the original detection map, without a faithfulness assumption. -/
theorem mono_opcycleDetection_map_iff (φ : S ⟶ T) :
    Mono (homologyOpcycleDetection (H.mapShortComplex.map φ)) ↔
      Mono (H.map (homologyOpcycleDetection φ)) := by
  calc
    _ ↔ Mono (homologyOpcycleDetection (H.mapShortComplex.map φ) ≫
        (biprod.mapIso (T.mapOpcyclesIso H) (Iso.refl (H.obj S.X₃))).hom) := by
      rw [mono_comp_iff_of_mono]
    _ ↔ Mono ((S.mapOpcyclesIso H).hom ≫ H.map (homologyOpcycleDetection φ) ≫
        (H.mapBiprod T.opcycles S.X₃).hom) := by
      rw [homologyOpcycleDetection_map]
    _ ↔ _ := by rw [mono_comp_iff_of_isIso, mono_comp_iff_of_mono]

/-- The sharp criterion for the mapped homology map is the monicity of the
functor's image of the original joint opcycle-detection map. -/
theorem mono_homologyMap_map_iff_mono_image_opcycleDetection (φ : S ⟶ T) :
    Mono (homologyMap (H.mapShortComplex.map φ)) ↔
      Mono (H.map (homologyOpcycleDetection φ)) :=
  (mono_homologyMap_iff_mono_opcycleDetection (H.mapShortComplex.map φ)).trans
    (mono_opcycleDetection_map_iff H φ)

/-- An exact additive functor preserves detection by target opcycles and the
original outgoing source map, and hence the sharp monic-homology criterion. -/
theorem mono_opcycleDetection_map (φ : S ⟶ T)
    (h : Mono (homologyOpcycleDetection φ)) :
    Mono (homologyOpcycleDetection (H.mapShortComplex.map φ)) := by
  apply (mono_opcycleDetection_map_iff H φ).2
  letI := h
  infer_instance

/-- A faithful exact additive functor also reflects the original sharp
opcycle-detection criterion. -/
theorem mono_opcycleDetection_map_iff_of_faithful [H.Faithful] (φ : S ⟶ T) :
    Mono (homologyOpcycleDetection (H.mapShortComplex.map φ)) ↔
      Mono (homologyOpcycleDetection φ) :=
  (mono_opcycleDetection_map_iff H φ).trans (H.mono_map_iff_mono _)

end Detection

end CategoryTheory.ShortComplex
