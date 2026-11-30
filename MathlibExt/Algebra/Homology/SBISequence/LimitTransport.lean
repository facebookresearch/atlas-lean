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

public import MathlibExt.Algebra.Homology.SBISequence.Pointwise
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-!
# Coefficient transport of actual SBI limits

A zero-preserving coefficient functor preserving the specified shape of limits
compares the native ordinary and cyclic limits. The comparisons assemble as a
morphism of the existing SBI diagrams, preserving the actual I, S and B maps
and every cone projection and lift. The native limit comparison is reused.

There is no exactness assumption or conclusion, and no inferred preservation
of arbitrary inverse limits. Category, morphism and index universes are independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

universe u v u' v' u'' v'' j j'

namespace CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
  {J : Type j} [Category.{j'} J]
  [HasLimitsOfShape J C] [HasLimitsOfShape J D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesLimitsOfShape J F]

/-- Native ordinary and cyclic limit comparisons assemble the coefficient SBI isomorphism. -/
def mapLimitIso (K : J ⥤ NatSBIDiagram (A := C)) :
    (mapFunctor F).obj (limitDiagram K) ≅ limitDiagram (K ⋙ mapFunctor F) :=
  Hom.isoOfComponents
    (fun n => preservesLimitIso F (K ⋙ evalH n))
    (fun n => preservesLimitIso F (K ⋙ evalHC n))
    (fun n => (preservesLimitNatIso F).hom.naturality ((indexingFunctor.obj K).I n))
    (fun n => (preservesLimitNatIso F).hom.naturality ((indexingFunctor.obj K).S n))
    (fun n => (preservesLimitNatIso F).hom.naturality ((indexingFunctor.obj K).B n))

/-- The forward ordinary component is the existing native limit comparison. -/
@[simp]
theorem map_limit_iso_hMap (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (mapLimitIso F K).hom.hMap n = (preservesLimitIso F (K ⋙ evalH n)).hom := rfl

/-- The forward cyclic component is the existing native limit comparison. -/
@[simp]
theorem map_limit_iso_hcMap (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (mapLimitIso F K).hom.hcMap n = (preservesLimitIso F (K ⋙ evalHC n)).hom := rfl

/-- The inverse ordinary component is the native inverse limit comparison. -/
@[simp]
theorem map_limit_iso_inv_hMap (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (mapLimitIso F K).inv.hMap n = (preservesLimitIso F (K ⋙ evalH n)).inv := rfl

/-- The inverse cyclic component is the native inverse limit comparison. -/
@[simp]
theorem map_limit_iso_inv_hcMap (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    (mapLimitIso F K).inv.hcMap n = (preservesLimitIso F (K ⋙ evalHC n)).inv := rfl

/-- The coefficient comparison follows every actual SBI stage projection. -/
@[reassoc]
theorem map_limit_iso_π (K : J ⥤ NatSBIDiagram (A := C)) (r : J) :
    (mapLimitIso F K).hom ≫ πLimit (K ⋙ mapFunctor F) r = (mapFunctor F).map (πLimit K r) := by
  apply hom_ext
  · intro n; exact preservesLimitIso_hom_π (G := F) (F := K ⋙ evalH n) r
  · intro n; exact preservesLimitIso_hom_π (G := F) (F := K ⋙ evalHC n) r

/-- The inverse coefficient comparison follows the same mapped stage projection. -/
@[reassoc]
theorem map_limit_iso_inv_π (K : J ⥤ NatSBIDiagram (A := C)) (r : J) :
    (mapLimitIso F K).inv ≫ (mapFunctor F).map (πLimit K r) = πLimit (K ⋙ mapFunctor F) r := by
  apply (cancel_epi (mapLimitIso F K).hom).1
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp, map_limit_iso_π]

/-- A coefficient image of an actual compatible cone has the native mapped SBI lift. -/
@[reassoc]
theorem map_limit_lift {K : J ⥤ NatSBIDiagram (A := C)} (s : Cone K) :
    (mapFunctor F).map (limitLift s) ≫ (mapLimitIso F K).hom =
      limitLift ((mapFunctor F).mapCone s) := by
  apply limit_hom_ext (K ⋙ mapFunctor F)
  intro r
  rw [Category.assoc, map_limit_iso_π, ← Functor.map_comp, limit_lift_π, limit_lift_π]
  rfl

/-- The coefficient comparison is natural in actual indexed SBI transformations. -/
@[reassoc]
theorem map_limit_iso_naturality {K L : J ⥤ NatSBIDiagram (A := C)} (τ : K ⟶ L) :
    (mapFunctor F).map (limitFunctor.map τ) ≫ (mapLimitIso F L).hom =
      (mapLimitIso F K).hom ≫ limitFunctor.map (Functor.whiskerRight τ (mapFunctor F)) := by
  apply hom_ext
  · intro n
    exact (preservesLimitNatIso F).hom.naturality (Functor.whiskerRight τ (evalH n))
  · intro n
    exact (preservesLimitNatIso F).hom.naturality (Functor.whiskerRight τ (evalHC n))

/-- Coefficient transport and the SBI limit functor commute naturally. -/
def mapLimitNatIso :
    (limitFunctor (J := J) (C := C)) ⋙ mapFunctor F ≅
      (Functor.whiskeringRight J (NatSBIDiagram (A := C)) (NatSBIDiagram (A := D))).obj
          (mapFunctor F) ⋙ (limitFunctor (J := J) (C := D)) :=
  NatIso.ofComponents (mapLimitIso F) (map_limit_iso_naturality F)

/-- The actual SBI inclusion is preserved through the native limit comparison. -/
@[reassoc]
theorem map_limit_I (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    F.map ((limitDiagram K).I n) ≫ (mapLimitIso F K).hom.hcMap n =
      (mapLimitIso F K).hom.hMap n ≫ (limitDiagram (K ⋙ mapFunctor F)).I n :=
  (mapLimitIso F K).hom.I_naturality n

/-- The actual SBI periodicity is preserved through the native limit comparison. -/
@[reassoc]
theorem map_limit_S (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    F.map ((limitDiagram K).S n) ≫ (mapLimitIso F K).hom.hcMap n =
      (mapLimitIso F K).hom.hcMap (n + 2) ≫ (limitDiagram (K ⋙ mapFunctor F)).S n :=
  (mapLimitIso F K).hom.S_naturality n

/-- The actual SBI connecting map is preserved through the native limit comparison. -/
@[reassoc]
theorem map_limit_B (K : J ⥤ NatSBIDiagram (A := C)) (n : ℕ) :
    F.map ((limitDiagram K).B n) ≫ (mapLimitIso F K).hom.hMap (n + 1) =
      (mapLimitIso F K).hom.hcMap n ≫ (limitDiagram (K ⋙ mapFunctor F)).B n :=
  (mapLimitIso F K).hom.B_naturality n

section Composition

variable {E : Type u''} [Category.{v''} E] [HasZeroMorphisms E] [HasLimitsOfShape J E]
  (G : D ⥤ E) [G.PreservesZeroMorphisms] [PreservesLimitsOfShape J G]

/-- Successive coefficient comparisons agree with the comparison for their composite. -/
theorem map_limit_iso_comp (K : J ⥤ NatSBIDiagram (A := C)) :
    (mapFunctor G).mapIso (mapLimitIso F K) ≪≫ mapLimitIso G (K ⋙ mapFunctor F) =
      mapLimitIso (F ⋙ G) K := by
  apply Iso.ext
  apply limit_hom_ext (K ⋙ mapFunctor (F ⋙ G))
  intro r
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [map_limit_iso_π, ← Functor.map_comp, map_limit_iso_π, map_limit_iso_π]
  rfl

end Composition

end CategoryTheory.NatSBIDiagram

namespace CategoryTheory.NatSBIDiagram

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {J : Type j} [Category.{j'} J] [HasLimitsOfShape J C]

/-- The coefficient identity gives the identity limit comparison on actual SBI terms. -/
theorem map_limit_iso_id (K : J ⥤ NatSBIDiagram (A := C)) :
    mapLimitIso (𝟭 C) K = Iso.refl (limitDiagram K) := by
  apply Iso.ext
  apply limit_hom_ext K
  intro r
  simpa only [Iso.refl_hom, Category.id_comp] using map_limit_iso_π (𝟭 C) K r

end CategoryTheory.NatSBIDiagram
