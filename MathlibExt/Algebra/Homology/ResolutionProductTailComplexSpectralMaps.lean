/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailImageMaps
public import MathlibExt.Algebra.Homology.SpectralObject.FirstPageMapNaturality
public import MathlibExt.Algebra.Homology.SpectralObject.SpectralSequenceMap

/-!
# Actual complex lifts on the original tail spectral sequence

The same native tail and total maps extend to the integer diagram with zero
bottom and actual-total top. The native quotient spectral-object construction
then gives a genuine spectral-sequence morphism, preserving identity and
composition. Its first page retains the original adjacent-tail quotient map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject HomologicalComplex HomologicalComplex₂

universe u v

namespace HomologicalComplex₂.ResolutionProductTailComplexMorphism

variable {D : Type u} [Category.{v} D] [Abelian D]
  {K L M : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)}
  [K.HasTotal (.down ℤ)] [L.HasTotal (.down ℤ)] [M.HasTotal (.down ℤ)]

/-- The actual tail maps extend with the original total map at the top endpoint. -/
def diagramHom (w : K ⟶ L) : L.dualResolutionTailEIntFunctor ⟶
    K.dualResolutionTailEIntFunctor where
  app i := WithBotTop.rec (𝟙 _) (fun j => dualResolutionTailHom w (-j)) (oppositeTotalMap w) i
  naturality i j f := by
    have hf := leOfHom f
    induction i using WithBotTop.rec <;> induction j using WithBotTop.rec
    all_goals try simp at hf
    all_goals dsimp only [dualResolutionTailEIntFunctor, Functor.integerCoconeEIntExtension]
    all_goals first
      | exact (dualResolutionTailHom_cutoff w (by omega)).symm
      | exact (dualResolutionTailHom_inclusion w _).symm
      | simp only [zero_comp, comp_zero, Category.id_comp, Category.comp_id]

/-- Identity lifts act identically on the full original diagram. -/
@[simp]
theorem diagramHom_id : diagramHom (𝟙 K) = 𝟙 K.dualResolutionTailEIntFunctor := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec with
  | bot => rfl
  | coe i =>
      change dualResolutionTailHom (𝟙 K) (-i) = 𝟙 _
      exact dualResolutionTailHom_id (-i)
  | top =>
      change oppositeTotalMap (𝟙 K) = 𝟙 _
      exact oppositeTotalMap_id

/-- The full diagram maps compose with the contravariant product-total convention. -/
@[reassoc]
theorem diagramHom_comp (w : K ⟶ L) (v : L ⟶ M) :
    diagramHom (w ≫ v) = diagramHom v ≫ diagramHom w := by
  apply NatTrans.ext
  funext i
  induction i using WithBotTop.rec with
  | bot => simp only [diagramHom, NatTrans.comp_app, Category.id_comp]
  | coe i =>
      change dualResolutionTailHom (w ≫ v) (-i) =
        dualResolutionTailHom v (-i) ≫ dualResolutionTailHom w (-i)
      exact dualResolutionTailHom_comp w v (-i)
  | top =>
      change oppositeTotalMap (w ≫ v) = oppositeTotalMap v ≫ oppositeTotalMap w
      exact oppositeTotalMap_comp w v

/-- The actual extended-diagram morphism gives the native quotient spectral-object morphism. -/
def spectralObjectHom (w : K ⟶ L) : L.dualResolutionTailSpectralObject ⟶
    K.dualResolutionTailSpectralObject :=
  ofMonicComplexDiagramMap (fun f => L.dualResolutionTailEIntFunctor_map_mono f)
    (fun f => K.dualResolutionTailEIntFunctor_map_mono f) (diagramHom w)

/-- The native successor homology squares are part of the resulting genuine sequence morphism. -/
def spectralSequenceHom (w : K ⟶ L) : L.dualResolutionTailSpectralSequence ⟶
    K.dualResolutionTailSpectralSequence :=
  (spectralObjectHom w).spectralSequenceMap coreE₁DecreasingCohomological

/-- The induced native sequence map preserves identities. -/
@[simp]
theorem spectralSequenceHom_id : spectralSequenceHom (𝟙 K) =
    𝟙 K.dualResolutionTailSpectralSequence := by
  simp only [spectralSequenceHom, spectralObjectHom, diagramHom_id,
    CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMap_id,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_id]

/-- The induced native sequence maps preserve composition. -/
@[reassoc]
theorem spectralSequenceHom_comp (w : K ⟶ L) (v : L ⟶ M) :
    spectralSequenceHom (w ≫ v) = spectralSequenceHom v ≫ spectralSequenceHom w := by
  simp only [spectralSequenceHom, spectralObjectHom, diagramHom_comp,
    CategoryTheory.Abelian.SpectralObject.ofMonicComplexDiagramMap_comp,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp]

open ResolutionProductTailCommonBoundary

@[simp]
private theorem diagramHom_app_coe (w : K ⟶ L) (i : ℤ) :
    (diagramHom w).app (i : EInt) = dualResolutionTailHom w (-i) := rfl

private theorem diagramHom_negCut (w : K ⟶ L) (p : ℤ) :
    (diagramHom w).app ((-p : ℤ) : EInt) ≫ (K.dualResolutionTailNegCutIso p).hom =
      (L.dualResolutionTailNegCutIso p).hom ≫ dualResolutionTailHom w p := by
  rw [diagramHom_app_coe]
  dsimp only [dualResolutionTailNegCutIso]
  have transport {a b : ℤ} (h : a = b) : dualResolutionTailHom w a ≫
      (eqToIso (congrArg K.dualResolutionTail h)).hom =
        (eqToIso (congrArg L.dualResolutionTail h)).hom ≫ dualResolutionTailHom w b := by
    subst b
    simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact transport (neg_neg p)

private abbrev adjacentArrow (p : ℤ) : ((-(p + 1) : ℤ) : EInt) ⟶ ((-p : ℤ) : EInt) :=
  homOfLE (by simp; omega)

private theorem intervalHom_naturality (w : K ⟶ L) (p : ℤ) :
    (intervalQuotientNatTrans (diagramHom w)).app (mk₁ (adjacentArrow p)) ≫
        (K.dualResolutionTailIntervalComplexIso p (p + 1) (by omega)).hom =
      (L.dualResolutionTailIntervalComplexIso p (p + 1) (by omega)).hom ≫
        layerCoefficient (fun a => dualResolutionTailHom w a)
          (fun a b h => (dualResolutionTailHom_cutoff w h).symm) p := by
  apply (cancel_epi (cokernel.π (L.dualResolutionTailEIntFunctor.map (adjacentArrow p)))).1
  simp only [Category.assoc, intervalQuotientNatTrans_π_assoc,
    dualResolutionTailIntervalComplexIso_π, dualResolutionTailIntervalComplexIso_π_assoc,
    diagramHom_negCut, diagramHom_negCut_assoc, layerCoefficient_π]

private theorem intervalHomology_naturality (w : K ⟶ L) (p n : ℤ) :
    ((spectralObjectHom w).hom n).app (mk₁ (adjacentArrow p)) ≫
        (K.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom =
      (L.dualResolutionTailIntervalHomologyIso p (p + 1) n (by omega)).hom ≫
        homologyMap (layerCoefficient (fun a => dualResolutionTailHom w a)
          (fun a b h => (dualResolutionTailHom_cutoff w h).symm) p) n := by
  change homologyMap ((intervalQuotientNatTrans (diagramHom w)).app (mk₁ (adjacentArrow p))) n ≫
      homologyMap (K.dualResolutionTailIntervalComplexIso p (p + 1) (by omega)).hom n =
    homologyMap (L.dualResolutionTailIntervalComplexIso p (p + 1) (by omega)).hom n ≫ _
  rw [← homologyMap_comp, ← homologyMap_comp, intervalHom_naturality]

/-- The native first-page map is the actual adjacent-tail homology map under the original chart. -/
@[reassoc]
theorem firstPageHom_naturality (w : K ⟶ L) (p q : ℤ) :
    ((spectralSequenceHom w).hom 1 le_rfl).f (p, q) ≫ (finiteStageFirstLayerIso K p q).hom =
      (finiteStageFirstLayerIso L p q).hom ≫ homologyMap
        (layerCoefficient (fun a => dualResolutionTailHom w a)
          (fun a b h => (dualResolutionTailHom_cutoff w h).symm) p) (p + q) := by
  rw [finiteStageFirstLayerIso_eq_original, finiteStageFirstLayerIso_eq_original]
  let eL := L.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
    coreE₁DecreasingCohomological (p, q) ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
    (by congr 1; omega) rfl (p + q) rfl
  let eK := K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
    coreE₁DecreasingCohomological (p, q) ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
    (by congr 1; omega) rfl (p + q) rfl
  have h : ((spectralSequenceHom w).hom 1 le_rfl).f (p, q) ≫ eK.hom =
      eL.hom ≫ ((spectralObjectHom w).hom (p + q)).app (mk₁ (adjacentArrow p)) :=
    (spectralObjectHom w).spectralSequenceFirstPageXIso_naturality
      coreE₁DecreasingCohomological (p, q) ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
      (by congr 1; omega) rfl (p + q) rfl
  change _ ≫ (eK.hom ≫ (K.dualResolutionTailIntervalHomologyIso p (p + 1)
      (p + q) (by omega)).hom) =
    (eL.hom ≫ (L.dualResolutionTailIntervalHomologyIso p (p + 1) (p + q) (by omega)).hom) ≫ _
  rw [← Category.assoc, h, Category.assoc, intervalHomology_naturality, ← Category.assoc]

end HomologicalComplex₂.ResolutionProductTailComplexMorphism
