/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplexTargetNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.TargetTransformation

/-!
# Target naturality of the canonical spectral-object sequence comparison

The original interval map of an arbitrary target transformation preserves
the canonical `E` comparisons by native short-complex homology naturality.
These equations give the full raw-page cochain square. With the original
spectral-sequence data, the same page maps identify the target
transformation of the native sequence with the sequence map of its actual
interval transformation.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Abelian.SpectralObject HomologicalComplex

universe uC vC uD vD uI vI uK

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

section EObject

variable {I : Type uI} [Category.{vI} I] (X : SpectralObject C I) (τ : F ⟶ G)

/-- The original interval target transformation preserves the canonical
comparison of every `E` window. -/
@[reassoc]
theorem mapSpectralObjectEIso_naturality_target
    {i₀ i₁ i₂ i₃ : I} (f₁ : i₀ ⟶ i₁) (f₂ : i₁ ⟶ i₂) (f₃ : i₂ ⟶ i₃)
    (n₀ n₁ n₂ : ℤ) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    τ.app (X.E f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) ≫
        (G.mapSpectralObjectEIso X f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).hom =
      (F.mapSpectralObjectEIso X f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).hom ≫
        (mapFunctorTargetHom X τ).EMap f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ := by
  change τ.app ((X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).homology) ≫
      ((X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).mapHomologyIso G).inv =
    ((X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).mapHomologyIso F).inv ≫
      ShortComplex.homologyMap
        ((X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).mapNatTrans τ)
  exact NatTrans.app_homology_comp_mapHomologyIso_inv τ _

end EObject

section Pages

variable {I : Type uI} [Preorder I] {K : Type uK}
  {c : ℤ → ComplexShape K} {r₀ : ℤ}
  (X : SpectralObject C I) (data : SpectralSequenceDataCore I c r₀) (τ : F ⟶ G)

/-- The native interval transformation gives the whole raw-page
cochain square through the original canonical `E` comparisons. -/
@[reassoc]
theorem mapSpectralObjectPageIso_naturality_target (r : ℤ) (hr : r₀ ≤ r) :
    (τ.mapHomologicalComplex (c r)).app (Abelian.SpectralObject.SpectralSequence.page X data r hr) ≫
        (G.mapSpectralObjectPageIso X data r hr).hom =
      (F.mapSpectralObjectPageIso X data r hr).hom ≫
        (mapFunctorTargetHom X τ).pageMap data r hr := by
  ext k
  exact mapSpectralObjectEIso_naturality_target X τ
    (homOfLE (data.le₀₁ r k hr)) (homOfLE (data.le₁₂ k))
    (homOfLE (data.le₂₃ r k hr))
    (data.deg k - 1) (data.deg k) (data.deg k + 1) (by omega) (by omega)

variable [X.HasSpectralSequence data]

local instance mappedFunctor_hasSpectralSequence (T : C ⥤ D) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] :
    (X.mapFunctor T).HasSpectralSequence data := by
  change (T.mapSpectralObject X).HasSpectralSequence data
  infer_instance

unseal CategoryTheory.Abelian.SpectralObject.spectralSequence in
/-- The original target transformation is natural for the canonical
comparison of full spectral sequences, with the same object and sequence data. -/
@[reassoc]
theorem mapSpectralObjectSpectralSequenceIso_naturality_target :
    (τ.mapSpectralSequence c r₀).app (X.spectralSequence data) ≫
        (G.mapSpectralObjectSpectralSequenceIso X data).hom =
      (F.mapSpectralObjectSpectralSequenceIso X data).hom ≫
        (mapFunctorTargetHom X τ).spectralSequenceMap data := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  simp only [CategoryTheory.SpectralSequence.comp_hom, NatTrans.mapSpectralSequence_app_hom,
    mapSpectralObjectSpectralSequenceIso_hom_hom, SpectralObject.Hom.spectralSequenceMap_hom]
  simpa only [mapSpectralObjectSpectralSequencePageIso,
    SpectralObject.Hom.spectralSequencePageMap] using
      mapSpectralObjectPageIso_naturality_target X data τ r hr

/-- The inverse canonical reader preserves the same full target
transformation and original interval-induced sequence map. -/
@[reassoc]
theorem mapSpectralObjectSpectralSequenceIso_inv_naturality_target :
    (F.mapSpectralObjectSpectralSequenceIso X data).inv ≫
        (τ.mapSpectralSequence c r₀).app (X.spectralSequence data) =
      (mapFunctorTargetHom X τ).spectralSequenceMap data ≫
        (G.mapSpectralObjectSpectralSequenceIso X data).inv := by
  apply (cancel_mono (G.mapSpectralObjectSpectralSequenceIso X data).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [mapSpectralObjectSpectralSequenceIso_naturality_target X data τ,
    Iso.inv_hom_id_assoc]

end Pages

end CategoryTheory.Functor
