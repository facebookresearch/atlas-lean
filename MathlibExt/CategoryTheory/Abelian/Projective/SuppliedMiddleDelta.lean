/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Abelian.Projective.SuppliedMiddleMorphisms
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.LongExact

/-!
# Connecting-map independence for an actual supplied middle resolution

Any two projective horseshoe data admit a strict comparison over identity of the original
augmentation row. With the same endpoint resolutions, identity endpoint maps identify their
raw mapped homology boundaries. With arbitrary endpoint resolutions, native identity lifts and
derived connecting-map naturality identify their computed left-derived boundaries.

In particular the middle resolution computed from an actual degreewise short exact row gives
the canonical native LDdelta, retaining the supplied middle complex and augmentation. No
middle resolution, connecting equality or comparison isomorphism is an extra input.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.LeftDerivedDelta HomologicalComplex

universe uC vC uD vD

namespace CategoryTheory.ProjectiveResolution.HorseshoeData

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {A : ShortComplex C} {hA : A.ShortExact}
  {P₁ : ProjectiveResolution A.X₁} {P₃ : ProjectiveResolution A.X₃}

/-- Actual identity endpoint maps and a strict middle comparison identify raw mapped connecting
maps without any global projective-resolution or functor exactness hypothesis. -/
theorem mapped_delta_eq (H K : HorseshoeData hA P₁ P₃) (F : C ⥤ D) [F.Additive]
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (H.mapped_shortExact F).δ i j hij = (K.mapped_shortExact F).δ i j hij := by
  obtain ⟨α⟩ := HorseshoeData.nonempty_hom hA hA P₁ P₃ P₁ P₃ H K (𝟙 A)
    (ProjectiveResolution.Hom.id P₁) (ProjectiveResolution.Hom.id P₃)
  have hi : H.i ≫ α.hom = K.i := by
    simpa only [ProjectiveResolution.Hom.id_hom, Category.id_comp] using α.comm_i
  have hp : α.hom ≫ K.p = H.p := by
    simpa only [ProjectiveResolution.Hom.id_hom, Category.comp_id] using α.comm_p
  let G := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let μ : H.mapped F ⟶ K.mapped F :=
    { τ₁ := 𝟙 _
      τ₂ := G.map α.hom
      τ₃ := 𝟙 _
      comm₁₂ := by
        change 𝟙 _ ≫ G.map K.i = G.map H.i ≫ G.map α.hom
        rw [Category.id_comp, ← G.map_comp, hi]
      comm₂₃ := by
        change G.map α.hom ≫ G.map K.p = G.map H.p ≫ 𝟙 _
        rw [Category.comp_id, ← G.map_comp, hp] }
  have h := HomologicalComplex.HomologySequence.δ_naturality μ
    (H.mapped_shortExact F) (K.mapped_shortExact F) i j hij
  change (H.mapped_shortExact F).δ i j hij ≫ homologyMap (𝟙 _) j =
    homologyMap (𝟙 _) i ≫ (K.mapped_shortExact F).δ i j hij at h
  simpa only [homologyMap_id, Category.comp_id, Category.id_comp] using h

/-- The actual supplied middle and the canonical horseshoe with the same given endpoints have
the same raw mapped connecting map. -/
theorem mapped_delta_eq_canonical (H : HorseshoeData hA P₁ P₃)
    (F : C ⥤ D) [F.Additive] (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    (H.mapped_shortExact F).δ i j hij =
      ((ProjectiveResolution.horseshoe hA P₁ P₃).mapped_shortExact F).δ i j hij :=
  mapped_delta_eq H (ProjectiveResolution.horseshoe hA P₁ P₃) F i j hij

section Derived

variable [HasProjectiveResolutions C]

/-- Native identity lifts between the actual endpoint resolutions prove independence of the
computed left-derived connecting map from every middle and endpoint resolution choice. -/
theorem delta_eq_any_endpoints
    {Q₁ : ProjectiveResolution A.X₁} {Q₃ : ProjectiveResolution A.X₃}
    (H : HorseshoeData hA P₁ P₃) (K : HorseshoeData hA Q₁ Q₃)
    (F : C ⥤ D) [F.Additive] (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j) :
    H.delta F i j hij = K.delta F i j hij := by
  let u := ProjectiveResolution.liftHom (𝟙 A.X₁) P₁ Q₁
  let w := ProjectiveResolution.liftHom (𝟙 A.X₃) P₃ Q₃
  obtain ⟨α⟩ := HorseshoeData.nonempty_hom hA hA P₁ P₃ Q₁ Q₃ H K (𝟙 A) u w
  have h := α.delta_naturality F i j hij
  change H.delta F i j hij ≫ (F.leftDerived j).map (𝟙 A.X₁) =
    (F.leftDerived i).map (𝟙 A.X₃) ≫ K.delta F i j hij at h
  simpa only [Functor.map_id, Category.comp_id, Category.id_comp] using h

/-- Every actual compatible projective horseshoe computes the original native LDdelta. -/
theorem delta_eq_LDdelta (H : HorseshoeData hA P₁ P₃)
    (F : C ⥤ D) [F.Additive] (n : ℕ) :
    H.delta F (n + 1) n (ComplexShape.down_mk (n + 1) n rfl) = LDdelta F n A hA :=
  delta_eq_any_endpoints H (LDhorseshoe A hA) F (n + 1) n
    (ComplexShape.down_mk (n + 1) n rfl)

/-- The middle resolution built from the actual supplied degreewise short exact chain row and
original augmentation computes LDdelta, with only the two given endpoint resolutions. -/
theorem suppliedMiddle_delta_eq_LDdelta (A : ShortComplex C) (hA : A.ShortExact)
    (P₁ : ProjectiveResolution A.X₁) (P₃ : ProjectiveResolution A.X₃)
    (K₂ : ChainComplex C ℕ) (f : P₁.complex ⟶ K₂) (g : K₂ ⟶ P₃.complex)
    (hfg : f ≫ g = 0)
    (hRows : ∀ k, ((ShortComplex.mk f g hfg).map (eval C (ComplexShape.down ℕ) k)).ShortExact)
    (π₂ : K₂ ⟶ (ChainComplex.single₀ C).obj A.X₂)
    (hleft : P₁.π ≫ (ChainComplex.single₀ C).map A.f = f ≫ π₂)
    (hright : π₂ ≫ (ChainComplex.single₀ C).map A.g = g ≫ P₃.π)
    (F : C ⥤ D) [F.Additive] (n : ℕ) :
    (horseshoeOfDegreewiseShortExact A hA P₁ P₃ K₂ f g hfg hRows π₂ hleft hright).delta
      F (n + 1) n (ComplexShape.down_mk (n + 1) n rfl) = LDdelta F n A hA :=
  delta_eq_LDdelta _ F n

end Derived

end CategoryTheory.ProjectiveResolution.HorseshoeData
