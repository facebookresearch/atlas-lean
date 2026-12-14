/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.MapFunctorHom
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.Square

/-!
# Identity and composition of spectral-sequence target transport

Applying two homology-preserving functors successively agrees with applying
their composite through a natural isomorphism of full spectral sequences.
Its pages are the canonical complex-composition isomorphisms. The successor
equation follows from composition of the canonical homology comparisons.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uE vE uK

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {K : Type uK} {c : ℤ → ComplexShape K} {r₀ : ℤ}

/-- Composing two zero- and homology-preserving functors preserves homology;
the preserved kernel and cokernel cones are mapped successively. -/
theorem CategoryTheory.Functor.preservesHomology_comp (T : C ⥤ D) (U : D ⥤ E)
    [T.PreservesZeroMorphisms] [T.PreservesHomology]
    [U.PreservesZeroMorphisms] [U.PreservesHomology] :
    (T ⋙ U).PreservesHomology where
  preservesKernels {X Y} f := by
    letI := Functor.PreservesHomology.preservesKernel T f
    letI := Functor.PreservesHomology.preservesKernel U (T.map f)
    refine preservesLimit_of_preserves_limit_cone (kernelIsKernel f) ?_
    apply (KernelFork.isLimitMapConeEquiv _ (T ⋙ U)).symm
    exact KernelFork.mapIsLimit _ (KernelFork.mapIsLimit _ (kernelIsKernel f) T) U
  preservesCokernels {X Y} f := by
    letI := Functor.PreservesHomology.preservesCokernel T f
    letI := Functor.PreservesHomology.preservesCokernel U (T.map f)
    refine preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f) ?_
    apply (CokernelCofork.isColimitMapCoconeEquiv _ (T ⋙ U)).symm
    exact CokernelCofork.mapIsColimit _
      (CokernelCofork.mapIsColimit _ (cokernelIsCokernel f) T) U

attribute [local instance] CategoryTheory.Functor.preservesHomology_comp

namespace CategoryTheory.ShortComplex

/-- The homology comparison for the identity functor acts identically on
the homology object, as determined by the cycle-class projection. -/
theorem mapHomologyIso_id_hom (S : ShortComplex C) :
    (S.mapHomologyIso (𝟭 C)).hom = 𝟙 S.homology := by
  have hc : (S.mapCyclesIso (𝟭 C)).hom = 𝟙 S.cycles := by
    apply (cancel_mono S.iCycles).1
    simpa only [Functor.id_map, Category.id_comp] using
      S.mapCyclesIso_hom_iCycles (𝟭 C)
  apply (cancel_epi S.homologyπ).1
  simpa only [hc, Functor.id_map, Category.id_comp, Category.comp_id] using
    S.homologyπ_comp_mapHomologyIso_hom (𝟭 C)

end CategoryTheory.ShortComplex

namespace HomologicalComplex

/-- The degreewise canonical homology comparison commutes with composition
of zero- and homology-preserving target functors. -/
theorem mapHomologyFunctorIso_comp_hom {a : ComplexShape K}
    (T : C ⥤ D) (U : D ⥤ E)
    [T.PreservesZeroMorphisms] [T.PreservesHomology]
    [U.PreservesZeroMorphisms] [U.PreservesHomology]
    (X : HomologicalComplex C a) (i : K) :
    (mapHomologyFunctorIso i U).hom.app ((T.mapHomologicalComplex a).obj X) ≫
        U.map ((mapHomologyFunctorIso i T).hom.app X) =
      (mapHomologyFunctorIso i (T ⋙ U)).hom.app X :=
  (CategoryTheory.ShortComplex.mapHomologyIso_comp_hom (X.sc i) T U).symm

end HomologicalComplex

namespace CategoryTheory.Functor

variable (T : C ⥤ D) (U : D ⥤ E)
  [T.PreservesZeroMorphisms] [T.PreservesHomology]
  [U.PreservesZeroMorphisms] [U.PreservesHomology]

/-- Successive target transport and composite target transport have the
same successor map through their canonical homology comparisons. -/
theorem mapSpectralSequence_comp_iso_hom (X : SpectralSequence C c r₀)
    (r r' : ℤ) (i : K) (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    ((U.mapSpectralSequence (T.mapSpectralSequence X)).iso r r' i hrr' hr).hom =
      (((T ⋙ U).mapSpectralSequence X).iso r r' i hrr' hr).hom := by
  simp only [mapSpectralSequence_iso, Iso.trans_hom, Functor.mapIso_hom, U.map_comp]
  rw [← Category.assoc, HomologicalComplex.mapHomologyFunctorIso_comp_hom]

/-- The natural comparison from two successive target transports to their
composite uses the canonical complex-composition map on every page. -/
def mapSpectralSequenceCompIso (X : SpectralSequence C c r₀) :
    U.mapSpectralSequence (T.mapSpectralSequence X) ≅ (T ⋙ U).mapSpectralSequence X where
  hom :=
    { hom r hr := 𝟙 _
      comm r r' i hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) i ≫ _ = _ ≫ 𝟙 _
        rw [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id]
        exact (mapSpectralSequence_comp_iso_hom T U X r r' i hrr' hr).symm }
  inv :=
    { hom r hr := 𝟙 _
      comm r r' i hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) i ≫ _ = _ ≫ 𝟙 _
        rw [HomologicalComplex.homologyMap_id, Category.id_comp, Category.comp_id]
        exact mapSpectralSequence_comp_iso_hom T U X r r' i hrr' hr }
  hom_inv_id := by
    apply CategoryTheory.SpectralSequence.hom_ext
    intro r hr
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _
  inv_hom_id := by
    apply CategoryTheory.SpectralSequence.hom_ext
    intro r hr
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _

/-- The full comparison has precisely the complex-composition
isomorphism on each page. -/
@[simp]
theorem mapSpectralSequenceCompIso_hom_hom (X : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) :
    (mapSpectralSequenceCompIso T U X).hom.hom r hr =
      (mapHomologicalComplexCompIso (Iso.refl (T ⋙ U)) (c r)).hom.app (X.page r hr) := rfl

/-- The composition comparison is natural for full spectral-sequence
morphisms, including their successor-homology equations. -/
@[reassoc]
theorem mapSpectralSequenceCompIso_naturality
    {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    U.mapSpectralSequenceHom (T.mapSpectralSequenceHom φ) ≫
        (mapSpectralSequenceCompIso T U Y).hom =
      (mapSpectralSequenceCompIso T U X).hom ≫ (T ⋙ U).mapSpectralSequenceHom φ := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  change (U.mapHomologicalComplex (c r)).map
      ((T.mapHomologicalComplex (c r)).map (φ.hom r hr)) ≫ 𝟙 _ =
    𝟙 _ ≫ (U.mapHomologicalComplex (c r)).map
      ((T.mapHomologicalComplex (c r)).map (φ.hom r hr))
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Successive full target-transport functors compare naturally with the
full transport functor of their composite. -/
def mapSpectralSequenceCompFunctorIso :
    T.mapSpectralSequenceFunctor (c := c) (r₀ := r₀) ⋙ U.mapSpectralSequenceFunctor ≅
      (T ⋙ U).mapSpectralSequenceFunctor :=
  NatIso.ofComponents (mapSpectralSequenceCompIso T U)
    (fun φ => mapSpectralSequenceCompIso_naturality T U φ)

/-- The identity target transport compares naturally with the original
full spectral sequence through the identity complex maps. -/
def mapSpectralSequenceIdIso (X : SpectralSequence C c r₀) :
    (𝟭 C).mapSpectralSequence X ≅ X where
  hom :=
    { hom r hr := 𝟙 _
      comm r r' i hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) i ≫ _ = _ ≫ 𝟙 _
        simp only [HomologicalComplex.homologyMap_id, mapSpectralSequence_iso,
          Iso.trans_hom, Functor.mapIso_hom, HomologicalComplex.mapHomologyFunctorIso_id_hom,
          Functor.id_map, Category.id_comp, Category.comp_id] }
  inv :=
    { hom r hr := 𝟙 _
      comm r r' i hrr' hr := by
        change HomologicalComplex.homologyMap (𝟙 _) i ≫ _ = _ ≫ 𝟙 _
        simp only [HomologicalComplex.homologyMap_id, mapSpectralSequence_iso,
          Iso.trans_hom, Functor.mapIso_hom, HomologicalComplex.mapHomologyFunctorIso_id_hom,
          Functor.id_map, Category.id_comp, Category.comp_id] }
  hom_inv_id := by
    apply CategoryTheory.SpectralSequence.hom_ext
    intro r hr
    exact Category.id_comp _
  inv_hom_id := by
    apply CategoryTheory.SpectralSequence.hom_ext
    intro r hr
    exact Category.id_comp _

/-- The identity full-sequence comparison has the identity
complex isomorphism on each page. -/
@[simp]
theorem mapSpectralSequenceIdIso_hom_hom (X : SpectralSequence C c r₀)
    (r : ℤ) (hr : r₀ ≤ r) :
    (mapSpectralSequenceIdIso X).hom.hom r hr =
      (mapHomologicalComplexIdIso C (c r)).hom.app (X.page r hr) := rfl

/-- The identity comparison is natural for the same full maps. -/
@[reassoc]
theorem mapSpectralSequenceIdIso_naturality
    {X Y : SpectralSequence C c r₀} (φ : X ⟶ Y) :
    (𝟭 C).mapSpectralSequenceHom φ ≫ (mapSpectralSequenceIdIso Y).hom =
      (mapSpectralSequenceIdIso X).hom ≫ φ := by
  apply CategoryTheory.SpectralSequence.hom_ext
  intro r hr
  change φ.hom r hr ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom r hr
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Identity coefficient transport compares naturally with the identity
functor on full spectral sequences. -/
def mapSpectralSequenceIdFunctorIso :
    (𝟭 C).mapSpectralSequenceFunctor (c := c) (r₀ := r₀) ≅ 𝟭 (SpectralSequence C c r₀) :=
  NatIso.ofComponents mapSpectralSequenceIdIso (fun φ => mapSpectralSequenceIdIso_naturality φ)

end CategoryTheory.Functor
