/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Comon.ReducedTransport

/-!
# Reconstruction under an additive strong monoidal functor

An additive functor preserves the specific unit/carrier biproduct of a
noncounital comonoid. Its strong unit comparison identifies the image unit with
the target unit. The resulting native biproduct isomorphism preserves the
actual reconstructed counit, coproduct and coaugmentation, naturally on maps.
No kernel preservation, global biproducts or flatness hypothesis is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ComonObj

universe u v u' v' u'' v''

namespace CategoryTheory.ComonObj.Reconstruction

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]

attribute [local instance] ComonObj.instTensorUnit

variable (B : Noncounital C)
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B)]
  [HasBinaryBiproduct (𝟙_ D) (F.obj (Noncounital.carrier B))]

/-- Reconstruction carrier transport is native biproduct preservation followed
by the inverse strong monoidal unit comparison on its first summand. -/
def carrierTransportIso : F.obj (carrier B) ≅ carrier (Noncounital.transportObj F B) :=
  Functor.mapBiprod F (𝟙_ C) (Noncounital.carrier B) ≪≫
    biprod.mapIso (Functor.Monoidal.εIso F).symm (Iso.refl _)

/-- The transported carrier isomorphism preserves the actual reconstructed
counit, including the inverse monoidal unit map. -/
@[reassoc]
theorem carrierTransportIso_counit :
    (carrierTransportIso F B).hom ≫ counit (Noncounital.transportObj F B) =
      F.map (counit B) ≫ Functor.OplaxMonoidal.η F := by
  change (Functor.mapBiprod F (𝟙_ C) (Noncounital.carrier B)).hom ≫
    biprod.map (Functor.OplaxMonoidal.η F) (𝟙 _) ≫ biprod.fst = _
  rw [Category.assoc, biprod.map_fst, ← Category.assoc,
    Functor.mapBiprod_hom, biprod.lift_fst]

/-- The transported carrier isomorphism preserves the actual second projection. -/
@[reassoc]
theorem carrierTransportIso_projection :
    (carrierTransportIso F B).hom ≫ projection (Noncounital.transportObj F B) =
      F.map (projection B) := by
  change (Functor.mapBiprod F (𝟙_ C) (Noncounital.carrier B)).hom ≫
    biprod.map (Functor.OplaxMonoidal.η F) (𝟙 _) ≫ biprod.snd = _
  rw [Category.assoc, biprod.map_snd, Category.comp_id,
    Functor.mapBiprod_hom, biprod.lift_snd]

/-- The image unit inclusion is the target unit inclusion after the inverse
strong unit comparison. This is derived by the two native biproduct projections. -/
@[reassoc]
theorem image_coaug_transport :
    F.map (coaug B) ≫ (carrierTransportIso F B).hom =
      Functor.OplaxMonoidal.η F ≫ coaug (Noncounital.transportObj F B) := by
  apply biprod.hom_ext
  · rw [Category.assoc, carrierTransportIso_counit, ← Category.assoc,
      ← F.map_comp, coaug_counit, F.map_id, Category.id_comp,
      Category.assoc, coaug_counit, Category.comp_id]
  · rw [Category.assoc, carrierTransportIso_projection, ← F.map_comp,
      coaug_projection, F.map_zero, Category.assoc, coaug_projection, comp_zero]

/-- The image second inclusion is exactly the target second inclusion. -/
@[reassoc]
theorem image_inclusion_transport :
    F.map (inclusion B) ≫ (carrierTransportIso F B).hom =
      inclusion (Noncounital.transportObj F B) := by
  apply biprod.hom_ext
  · rw [Category.assoc, carrierTransportIso_counit, ← Category.assoc,
      ← F.map_comp, inclusion_counit, F.map_zero, zero_comp, inclusion_counit]
  · rw [Category.assoc, carrierTransportIso_projection, ← F.map_comp,
      inclusion_projection, F.map_id, inclusion_projection]

/-- The full transported coaugmentation is the target coaugmentation, using
the actual two inverse unit comparisons. -/
@[reassoc]
theorem coaug_transport :
    Functor.LaxMonoidal.ε F ≫ F.map (coaug B) ≫ (carrierTransportIso F B).hom =
      coaug (Noncounital.transportObj F B) := by
  rw [image_coaug_transport, ← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]

private theorem unit_comul_transport :
    F.map Δ[𝟙_ C] ≫ Functor.OplaxMonoidal.δ F (𝟙_ C) (𝟙_ C) ≫
      (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η F) =
        Functor.OplaxMonoidal.η F ≫ Δ[𝟙_ D] :=
  (IsComonHom.hom_comul (Reduction.unitComonIso F).inv.hom).symm

private theorem leftInsertion_transport :
    F.map ((λ_ (Noncounital.carrier B)).inv ≫ (coaug B ⊗ₘ inclusion B)) ≫
      Functor.OplaxMonoidal.δ F (carrier B) (carrier B) ≫
        ((carrierTransportIso F B).hom ⊗ₘ (carrierTransportIso F B).hom) =
          (λ_ (F.obj (Noncounital.carrier B))).inv ≫
            (coaug (Noncounital.transportObj F B) ⊗ₘ
              inclusion (Noncounital.transportObj F B)) := by
  rw [F.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc,
    Category.assoc, tensorHom_comp_tensorHom,
    image_coaug_transport, image_inclusion_transport]
  have h :
      ((Functor.OplaxMonoidal.η F ≫ coaug (Noncounital.transportObj F B)) ⊗ₘ
        inclusion (Noncounital.transportObj F B)) =
          Functor.OplaxMonoidal.η F ▷ F.obj (Noncounital.carrier B) ≫
            (coaug (Noncounital.transportObj F B) ⊗ₘ
              inclusion (Noncounital.transportObj F B)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h, ← Category.assoc, ← Category.assoc,
    ← Functor.OplaxMonoidal.left_unitality]

private theorem rightInsertion_transport :
    F.map ((ρ_ (Noncounital.carrier B)).inv ≫ (inclusion B ⊗ₘ coaug B)) ≫
      Functor.OplaxMonoidal.δ F (carrier B) (carrier B) ≫
        ((carrierTransportIso F B).hom ⊗ₘ (carrierTransportIso F B).hom) =
          (ρ_ (F.obj (Noncounital.carrier B))).inv ≫
            (inclusion (Noncounital.transportObj F B) ⊗ₘ
              coaug (Noncounital.transportObj F B)) := by
  rw [F.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc,
    Category.assoc, tensorHom_comp_tensorHom,
    image_inclusion_transport, image_coaug_transport]
  have h :
      (inclusion (Noncounital.transportObj F B) ⊗ₘ
        (Functor.OplaxMonoidal.η F ≫ coaug (Noncounital.transportObj F B))) =
          F.obj (Noncounital.carrier B) ◁ Functor.OplaxMonoidal.η F ≫
            (inclusion (Noncounital.transportObj F B) ⊗ₘ
              coaug (Noncounital.transportObj F B)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [h, ← Category.assoc, ← Category.assoc,
    ← Functor.OplaxMonoidal.right_unitality]

private theorem reducedTerm_transport :
    F.map (Noncounital.comul B ≫ (inclusion B ⊗ₘ inclusion B)) ≫
      Functor.OplaxMonoidal.δ F (carrier B) (carrier B) ≫
        ((carrierTransportIso F B).hom ⊗ₘ (carrierTransportIso F B).hom) =
          Noncounital.comul (Noncounital.transportObj F B) ≫
            (inclusion (Noncounital.transportObj F B) ⊗ₘ
              inclusion (Noncounital.transportObj F B)) := by
  rw [F.map_comp, Category.assoc, ← Functor.OplaxMonoidal.δ_natural_assoc,
    Category.assoc, tensorHom_comp_tensorHom]
  simp only [image_inclusion_transport]
  rfl

/-- Reconstruction carrier transport preserves the coproduct. The image unit
and carrier inclusions generate the mapped biproduct; their equations are the
group-like unit law, the two unit insertion laws and inverse tensor naturality. -/
@[reassoc]
theorem carrierTransportIso_comul :
    (carrierTransportIso F B).hom ≫ comul (Noncounital.transportObj F B) =
      F.map (comul B) ≫ Functor.OplaxMonoidal.δ F (carrier B) (carrier B) ≫
        ((carrierTransportIso F B).hom ⊗ₘ (carrierTransportIso F B).hom) := by
  apply (cancel_epi (Functor.mapBiprod F (𝟙_ C) (Noncounital.carrier B)).inv).mp
  apply biprod.hom_ext'
  · simp only [Functor.mapBiprod_inv, biprod.inl_desc_assoc]
    rw [image_coaug_transport_assoc, coaug_comul, ← F.map_comp_assoc,
      coaug_comul, F.map_comp, Category.assoc,
      ← Functor.OplaxMonoidal.δ_natural_assoc, Category.assoc,
      tensorHom_comp_tensorHom]
    simp only [image_coaug_transport]
    rw [← tensorHom_comp_tensorHom, ← Category.assoc, unit_comul_transport]
  · simp only [Functor.mapBiprod_inv, biprod.inr_desc_assoc]
    rw [image_inclusion_transport_assoc, inclusion_comul,
      ← F.map_comp_assoc, inclusion_comul]
    simp only [summandComul, F.map_add, Preadditive.add_comp, Category.assoc]
    rw [leftInsertion_transport, rightInsertion_transport, reducedTerm_transport]

/-- Native reconstruction transport is an isomorphism of actual comonoids. -/
def comonoidTransportIso :
    (F.mapComon).obj (comonoid B) ≅ comonoid (Noncounital.transportObj F B) :=
  Comon.mkIso (carrierTransportIso F B)
    (carrierTransportIso_counit F B) (carrierTransportIso_comul F B)

/-- The native reconstruction isomorphism preserves the actual coaugmentation
and therefore lives in the target under category of the unit comonoid. -/
def coaugmentedTransportIso :
    (Reduction.transport F).obj (coaugmented B) ≅
      coaugmented (Noncounital.transportObj F B) :=
  Under.isoMk (comonoidTransportIso F B) (by
    apply Comon.ext
    exact coaug_transport F B)

variable {B} {B' : Noncounital C}
  [HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier B')]
  [HasBinaryBiproduct (𝟙_ D) (F.obj (Noncounital.carrier B'))]

/-- Reconstruction transport is natural on actual noncounital maps, retaining
the native counit and second-projection equations on both sides. -/
@[reassoc]
theorem carrierTransportIso_naturality (f : B ⟶ B') :
    F.map (map f) ≫ (carrierTransportIso F B').hom =
      (carrierTransportIso F B).hom ≫ map (Noncounital.transportMap F f) := by
  apply biprod.hom_ext
  · rw [Category.assoc, carrierTransportIso_counit, ← Category.assoc,
      ← F.map_comp, map_counit, Category.assoc, map_counit,
      carrierTransportIso_counit]
  · rw [Category.assoc, carrierTransportIso_projection, ← F.map_comp,
      map_projection, F.map_comp, Category.assoc, map_projection,
      ← Category.assoc, carrierTransportIso_projection]
    rfl

/-- The same reconstruction naturality square holds in the actual target
coaugmentation under category, with no chosen comparison compatibility premise. -/
@[reassoc]
theorem coaugmentedTransportIso_naturality (f : B ⟶ B') :
    (Reduction.transport F).map
        (Under.homMk (Comon.Hom.mk (map f)) (by
          apply Comon.ext
          exact coaug_map f)) ≫ (coaugmentedTransportIso F B').hom =
      (coaugmentedTransportIso F B).hom ≫
        Under.homMk (Comon.Hom.mk (map (Noncounital.transportMap F f))) (by
          apply Comon.ext
          exact coaug_map (Noncounital.transportMap F f)) := by
  apply Under.UnderMorphism.ext
  apply Comon.ext
  exact carrierTransportIso_naturality F f

/-- The canonical identity functor gives the identity carrier reconstruction
comparison, by the two actual native biproduct projections. -/
theorem carrierTransportIso_identity :
    (carrierTransportIso (𝟭 C) B).hom = 𝟙 (carrier B) := by
  apply biprod.hom_ext
  · rw [carrierTransportIso_counit]
    change counit B ≫ 𝟙 _ = 𝟙 _ ≫ counit B
    rw [Category.comp_id, Category.id_comp]
  · rw [carrierTransportIso_projection]
    exact (Category.id_comp (projection B)).symm

/-- Identity reconstruction transport agrees with the native identity
coaugmentation and noncounital transport isomorphisms. -/
theorem coaugmentedTransportIso_identity :
    (coaugmentedTransportIso (𝟭 C) B).hom ≫
        Under.homMk
          (Comon.Hom.mk (map ((Noncounital.transportIdIso (C := C)).hom.app B))) (by
            apply Comon.ext
            exact coaug_map _) =
      (Reduction.transportIdIso (C := C)).hom.app (coaugmented B) := by
  apply Under.UnderMorphism.ext
  apply Comon.ext
  have h : map ((Noncounital.transportIdIso (C := C)).hom.app B) = 𝟙 (carrier B) := by
    change biprod.map (𝟙 _) (𝟙 _) = 𝟙 _
    apply biprod.hom_ext'
    · simp only [biprod.inl_map, Category.id_comp, Category.comp_id]
    · simp only [biprod.inr_map, Category.id_comp, Category.comp_id]
  change (carrierTransportIso (𝟭 C) B).hom ≫
    map ((Noncounital.transportIdIso (C := C)).hom.app B) = 𝟙 _
  rw [h, Category.comp_id, carrierTransportIso_identity]

section Composition

variable {E : Type u''} [Category.{v''} E] [Preadditive E]
  [MonoidalCategory E] [MonoidalPreadditive E]
  (G : D ⥤ E) [G.Additive] [G.Monoidal]
  [HasBinaryBiproduct (𝟙_ E) (G.obj (F.obj (Noncounital.carrier B)))]

/-- Reconstruction carrier comparison through a composite is the iterated
comparison. The counit equation uses the actual composition of unit maps. -/
theorem carrierTransportIso_composition :
    (carrierTransportIso (F ⋙ G) B).hom =
      G.map (carrierTransportIso F B).hom ≫
        (carrierTransportIso G (Noncounital.transportObj F B)).hom := by
  apply biprod.hom_ext
  · rw [carrierTransportIso_counit, Category.assoc, carrierTransportIso_counit,
      ← Category.assoc, ← G.map_comp, carrierTransportIso_counit, G.map_comp]
    rw [Category.assoc]
  · rw [carrierTransportIso_projection, Category.assoc, carrierTransportIso_projection,
      ← G.map_comp, carrierTransportIso_projection]
    rfl

/-- Reconstruction transport through a composite is coherent with the actual
coaugmentation and noncounital composition isomorphisms. Every carrier and unit
map is derived; no chosen compatibility of the output comparisons is assumed. -/
theorem coaugmentedTransportIso_composition :
    (coaugmentedTransportIso (F ⋙ G) B).hom ≫
        Under.homMk (Comon.Hom.mk
          (map ((Noncounital.transportCompIso F G).hom.app B))) (by
            apply Comon.ext
            exact coaug_map _) =
      (Reduction.transportCompIso F G).hom.app (coaugmented B) ≫
        (Reduction.transport G).map ((coaugmentedTransportIso F B).hom) ≫
          (coaugmentedTransportIso G (Noncounital.transportObj F B)).hom := by
  apply Under.UnderMorphism.ext
  apply Comon.ext
  have h : map ((Noncounital.transportCompIso F G).hom.app B) =
      𝟙 (carrier (Noncounital.transportObj (F ⋙ G) B)) := by
    change biprod.map (𝟙 _) (𝟙 _) = 𝟙 _
    apply biprod.hom_ext'
    · simp only [biprod.inl_map, Category.id_comp, Category.comp_id]
    · simp only [biprod.inr_map, Category.id_comp, Category.comp_id]
  change (carrierTransportIso (F ⋙ G) B).hom ≫
      map ((Noncounital.transportCompIso F G).hom.app B) =
    𝟙 _ ≫ G.map (carrierTransportIso F B).hom ≫
      (carrierTransportIso G (Noncounital.transportObj F B)).hom
  rw [h, Category.comp_id, Category.id_comp]
  exact carrierTransportIso_composition F G

end Composition

section FunctorComparison

variable [∀ A : Noncounital C, HasBinaryBiproduct (𝟙_ C) (Noncounital.carrier A)]
  [∀ A : Noncounital D, HasBinaryBiproduct (𝟙_ D) (Noncounital.carrier A)]

/-- The objectwise reconstruction comparisons assemble into a natural
isomorphism of the two actual coaugmented functors. Only their unit/carrier
biproduct families are used. -/
def transportIso :
    reconstructionFunctor ⋙ Reduction.transport F ≅
      Noncounital.transport F ⋙ reconstructionFunctor :=
  NatIso.ofComponents (fun A => coaugmentedTransportIso F A) (by
    intro A A' f
    exact coaugmentedTransportIso_naturality F f)

end FunctorComparison

end CategoryTheory.ComonObj.Reconstruction
