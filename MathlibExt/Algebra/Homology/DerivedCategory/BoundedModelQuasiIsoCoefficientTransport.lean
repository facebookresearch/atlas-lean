/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedModelQuasiIsoFiltrationTransport

/-!
# Coefficient transformations and bounded-model transport

For additive functors `F,G : C ⥤ D`, a natural transformation `τ : F ⟶ G`
has a bounded right-derived transformation. Its commutation with shifts gives
a morphism of the mapped truncation spectral objects. Applying cohomology
and the spectral-sequence construction gives the coefficient maps of all
pages, with their differential and successor-page squares.

The same spectral-object morphism gives the restriction-kernel and graded
coefficient maps. Their squares commute with every input morphism, hence
with both directions of a localized quasi-isomorphism. The construction
uses the right-derived transformation and the existing kernel and page
maps; it does not require the coefficient transformation to be invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComposableArrows
open CategoryTheory.Abelian.SpectralObject SpectralSequenceDataCore

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  (τ : F ⟶ G)

local notation "t" => DerivedCategory.Plus.TStructure.t (C := C)
local notation "HD" => DerivedCategory.Plus.homologyFunctor D
local notation "SOF" => F.rightDerivedFunctorPlusSpectralObjectFunctor
local notation "SOG" => G.rightDerivedFunctorPlusSpectralObjectFunctor

/-- Apply the derived coefficient transformation to each interval of the truncation triangles. -/
private def boundedModelCoefficientTriangulatedHom (K : DerivedCategory.Plus C) :
    (t.spectralObjectFunctor.obj K).mapTriangulatedFunctor F.rightDerivedFunctorPlus ⟶
      (t.spectralObjectFunctor.obj K).mapTriangulatedFunctor G.rightDerivedFunctorPlus where
  hom := whiskerLeft (t.spectralObjectFunctor.obj K).ω₁ τ.rightDerivedFunctorPlus
  comm f g := by
    dsimp
    rw [Category.assoc, τ.rightDerivedFunctorPlus.shift_app_comm,
      ← Category.assoc, τ.rightDerivedFunctorPlus.naturality, Category.assoc]

/-- The interval transformations are natural in the original bounded derived object. -/
private def boundedModelCoefficientTriangulatedNatTrans :
    t.spectralObjectFunctor ⋙ F.rightDerivedFunctorPlus.mapTriangulatedSpectralObject EInt ⟶
      t.spectralObjectFunctor ⋙ G.rightDerivedFunctorPlus.mapTriangulatedSpectralObject EInt where
  app K := τ.boundedModelCoefficientTriangulatedHom K
  naturality f := by
    apply Triangulated.SpectralObject.hom_ext
    ext I
    exact τ.rightDerivedFunctorPlus.naturality
      ((t.spectralObjectFunctor.map f).hom.app I)

/-- Cohomology of the interval transformation gives the coefficient spectral-object map. -/
def boundedModelCoefficientSpectralObjects : SOF ⟶ SOG :=
  whiskerRight τ.boundedModelCoefficientTriangulatedNatTrans
    (Triangulated.SpectralObject.mapHomologicalFunctorFunctor (HD 0) EInt)

/-- On an interval, the coefficient map is cohomology of the derived transformation there. -/
@[simp]
theorem boundedModelCoefficientSpectralObjects_component
    (K : DerivedCategory.Plus C) (n : ℤ) (I : ComposableArrows EInt 1) :
    ((τ.boundedModelCoefficientSpectralObjects.app K).hom n).app I =
      (HD n).map (τ.rightDerivedFunctorPlus.app ((t.spectralObjectFunctor.obj K).ω₁.obj I)) :=
  rfl

/-- The coefficient map on the entire sequence is obtained from that spectral-object map. -/
def boundedModelCoefficientSpectralSequences :
    F.rightDerivedFunctorPlusSpectralSequenceFunctor ⟶
      G.rightDerivedFunctorPlusSpectralSequenceFunctor := by
  letI : ∀ X : Abelian.SpectralObject D EInt, X.HasSpectralSequence coreE₂Cohomological := by
    intro X
    infer_instance
  exact whiskerRight τ.boundedModelCoefficientSpectralObjects
    (spectralObjectSpectralSequenceFunctor coreE₂Cohomological)

/-- Its component is the original spectral-sequence map of the coefficient spectral object. -/
@[simp]
theorem boundedModelCoefficientSpectralSequences_app (K : DerivedCategory.Plus C) :
    τ.boundedModelCoefficientSpectralSequences.app K =
      (τ.boundedModelCoefficientSpectralObjects.app K).spectralSequenceMap
        coreE₂Cohomological := rfl

/-- The coefficient map on a page is the component of the same full sequence morphism. -/
def boundedModelCoefficientPageMap (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) :
    (F.rightDerivedFunctorPlusSpectralSequence K).page r hr ⟶
      (G.rightDerivedFunctorPlusSpectralSequence K).page r hr :=
  (τ.boundedModelCoefficientSpectralSequences.app K).hom r hr

/-- Its page formula is the page map of the coefficient spectral-object morphism. -/
@[simp]
theorem boundedModelCoefficientPageMap_eq (K : DerivedCategory.Plus C)
    (r : ℤ) (hr : 2 ≤ r) :
    τ.boundedModelCoefficientPageMap K r hr =
      (τ.boundedModelCoefficientSpectralObjects.app K).spectralSequencePageMap
        coreE₂Cohomological r hr := rfl

/-- Input maps and coefficient maps commute as morphisms of entire spectral sequences. -/
@[reassoc]
theorem boundedModelCoefficientSpectralSequence_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    F.rightDerivedFunctorPlusSpectralSequenceMap f ≫
        τ.boundedModelCoefficientSpectralSequences.app L =
      τ.boundedModelCoefficientSpectralSequences.app K ≫
        G.rightDerivedFunctorPlusSpectralSequenceMap f :=
  τ.boundedModelCoefficientSpectralSequences.naturality f

/-- The same input/coefficient square commutes on each page complex. -/
@[reassoc]
theorem boundedModelCoefficientPageMap_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (r : ℤ) (hr : 2 ≤ r) :
    F.rightDerivedFunctorPlusSpectralSequencePageMap f r hr ≫
        τ.boundedModelCoefficientPageMap L r hr =
      τ.boundedModelCoefficientPageMap K r hr ≫
        G.rightDerivedFunctorPlusSpectralSequencePageMap f r hr := by
  simpa only [SpectralSequence.comp_hom,
    Functor.rightDerivedFunctorPlusSpectralSequenceMap_hom,
    boundedModelCoefficientPageMap] using
    congrArg (fun s => s.hom r hr) (τ.boundedModelCoefficientSpectralSequence_naturality f)

/-- The coefficient map preserves the page differential, including its bidegree. -/
@[reassoc]
theorem boundedModelCoefficientPageMap_differential
    (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) (x y : ℤ × ℤ) :
    (τ.boundedModelCoefficientPageMap K r hr).f x ≫
        ((G.rightDerivedFunctorPlusSpectralSequence K).page r hr).d x y =
      ((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).d x y ≫
        (τ.boundedModelCoefficientPageMap K r hr).f y :=
  (τ.boundedModelCoefficientPageMap K r hr).comm x y

/-- The full coefficient map preserves the successor cohomology comparison. -/
@[reassoc]
theorem boundedModelCoefficientPageMap_successor
    (K : DerivedCategory.Plus C) (r r' : ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r) (p q : ℤ) :
    HomologicalComplex.homologyMap (τ.boundedModelCoefficientPageMap K r hr) (p, q) ≫
        ((G.rightDerivedFunctorPlusSpectralSequence K).iso r r' (p, q) hrr' hr).hom =
      ((F.rightDerivedFunctorPlusSpectralSequence K).iso r r' (p, q) hrr' hr).hom ≫
        (τ.boundedModelCoefficientPageMap K r' (by omega)).f (p, q) :=
  (τ.boundedModelCoefficientSpectralSequences.app K).comm r r' (p, q) hrr' hr

/-- A localized model isomorphism commutes with the coefficient map on every page. -/
@[reassoc]
theorem boundedModelCoefficientPageIso_square
    {K L : DerivedCategory.Plus C} (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) :
    (F.boundedModelPageIso e r hr).hom ≫ τ.boundedModelCoefficientPageMap L r hr =
      τ.boundedModelCoefficientPageMap K r hr ≫ (G.boundedModelPageIso e r hr).hom :=
  τ.boundedModelCoefficientPageMap_naturality e.hom r hr

/-- The inverse localized model map gives the reverse coefficient/page square. -/
@[reassoc]
theorem boundedModelCoefficientPageIso_inverse_square
    {K L : DerivedCategory.Plus C} (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) :
    (F.boundedModelPageIso e r hr).inv ≫ τ.boundedModelCoefficientPageMap K r hr =
      τ.boundedModelCoefficientPageMap L r hr ≫ (G.boundedModelPageIso e r hr).inv :=
  τ.boundedModelCoefficientPageMap_naturality e.inv r hr

/-- The coefficient filtration map is the kernel map of the same spectral-object morphism. -/
def boundedModelCoefficientFiltrationMap (K : DerivedCategory.Plus C) (n p : ℤ) :
    (F.rightDerivedFunctorPlusFiltration K n p : D) ⟶
      (G.rightDerivedFunctorPlusFiltration K n p : D) :=
  (τ.boundedModelCoefficientSpectralObjects.app K).stableIntervalKernelMap n
    ((n - p + 1 : ℤ) : EInt)

/-- Its inclusion square uses cohomology of the derived coefficient transformation. -/
@[reassoc]
theorem boundedModelCoefficientFiltrationMap_arrow
    (K : DerivedCategory.Plus C) (n p : ℤ) :
    τ.boundedModelCoefficientFiltrationMap K n p ≫
        (G.rightDerivedFunctorPlusFiltration K n p).arrow =
      (F.rightDerivedFunctorPlusFiltration K n p).arrow ≫
        (HD n).map (τ.rightDerivedFunctorPlus.app K) := by
  have hfull : ((τ.boundedModelCoefficientSpectralObjects.app K).hom n).app
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) =
      (HD n).map (τ.rightDerivedFunctorPlus.app K) := rfl
  simpa [boundedModelCoefficientFiltrationMap,
    Functor.rightDerivedFunctorPlusFiltration, stableIntervalFull, hfull] using
    (τ.boundedModelCoefficientSpectralObjects.app K).stableIntervalKernelMap_arrow
      n ((n - p + 1 : ℤ) : EInt)

/-- Coefficients preserve the adjacent inclusions of the restriction-kernel filtration. -/
@[reassoc]
theorem boundedModelCoefficientFiltrationMap_ordered
    (K : DerivedCategory.Plus C) (n p : ℤ) :
    Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
        (show p ≤ p + 1 by omega)) ≫ τ.boundedModelCoefficientFiltrationMap K n p =
      τ.boundedModelCoefficientFiltrationMap K n (p + 1) ≫
        Subobject.ofLE _ _ (G.rightDerivedFunctorPlusFiltration_antitone K n
          (show p ≤ p + 1 by omega)) := by
  have hcut : n - (p + 1) + 1 = n - p := by omega
  simpa [boundedModelCoefficientFiltrationMap,
    Functor.rightDerivedFunctorPlusFiltration, hcut] using
    (τ.boundedModelCoefficientSpectralObjects.app K).stableIntervalKernelMap_ordered
      n (show ((n - p : ℤ) : EInt) ≤ ((n - p + 1 : ℤ) : EInt) by simp)

/-- The coefficient/input square of kernel maps is detected by their common inclusion. -/
@[reassoc]
theorem boundedModelCoefficientFiltrationMap_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n p : ℤ) :
    F.rightDerivedFunctorPlusFiltrationMap f n p ≫
        τ.boundedModelCoefficientFiltrationMap L n p =
      τ.boundedModelCoefficientFiltrationMap K n p ≫
        G.rightDerivedFunctorPlusFiltrationMap f n p := by
  apply (cancel_mono (G.rightDerivedFunctorPlusFiltration L n p).arrow).1
  simp only [Category.assoc, boundedModelCoefficientFiltrationMap_arrow,
    boundedModelCoefficientFiltrationMap_arrow_assoc,
    Functor.rightDerivedFunctorPlusFiltrationMap_arrow,
    Functor.rightDerivedFunctorPlusFiltrationMap_arrow_assoc]
  rw [← (HD n).map_comp, τ.rightDerivedFunctorPlus.naturality, (HD n).map_comp]

/-- The coefficient graded map is the cokernel map of the same kernel square. -/
def boundedModelCoefficientGradedMap (K : DerivedCategory.Plus C) (n p : ℤ) :
    F.rightDerivedFunctorPlusGraded K n p ⟶ G.rightDerivedFunctorPlusGraded K n p := by
  have hcut : n - (p + 1) + 1 = n - p := by omega
  simpa [Functor.rightDerivedFunctorPlusGraded,
    Functor.rightDerivedFunctorPlusFiltration, stableIntervalKernelGraded, hcut] using
    (τ.boundedModelCoefficientSpectralObjects.app K).stableIntervalKernelGradedMap
      n (show ((n - p : ℤ) : EInt) ≤ ((n - p + 1 : ℤ) : EInt) by simp)

/-- The graded coefficient map retains the actual cokernel projections. -/
@[reassoc]
theorem boundedModelCoefficientGradedMap_π
    (K : DerivedCategory.Plus C) (n p : ℤ) :
    cokernel.π (Subobject.ofLE _ _ (F.rightDerivedFunctorPlusFiltration_antitone K n
        (show p ≤ p + 1 by omega))) ≫ τ.boundedModelCoefficientGradedMap K n p =
      τ.boundedModelCoefficientFiltrationMap K n p ≫
        cokernel.π (Subobject.ofLE _ _ (G.rightDerivedFunctorPlusFiltration_antitone K n
          (show p ≤ p + 1 by omega))) := by
  have hcut : n - (p + 1) + 1 = n - p := by omega
  simpa [boundedModelCoefficientGradedMap, boundedModelCoefficientFiltrationMap,
    Functor.rightDerivedFunctorPlusGraded, Functor.rightDerivedFunctorPlusFiltration,
    stableIntervalKernelGraded, hcut] using
    (τ.boundedModelCoefficientSpectralObjects.app K).stableIntervalKernelGradedMap_π
      n (show ((n - p : ℤ) : EInt) ≤ ((n - p + 1 : ℤ) : EInt) by simp)

/-- The coefficient/input square on graded pieces follows from the literal projection squares. -/
@[reassoc]
theorem boundedModelCoefficientGradedMap_naturality
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (n p : ℤ) :
    F.rightDerivedFunctorPlusGradedMap f n p ≫ τ.boundedModelCoefficientGradedMap L n p =
      τ.boundedModelCoefficientGradedMap K n p ≫ G.rightDerivedFunctorPlusGradedMap f n p := by
  apply (cancel_epi (cokernel.π (Subobject.ofLE _ _
    (F.rightDerivedFunctorPlusFiltration_antitone K n
      (show p ≤ p + 1 by omega))))).1
  simp only [Category.assoc, Functor.rightDerivedFunctorPlusGradedMap_π,
    Functor.rightDerivedFunctorPlusGradedMap_π_assoc,
    boundedModelCoefficientGradedMap_π, boundedModelCoefficientGradedMap_π_assoc]
  rw [← Category.assoc, τ.boundedModelCoefficientFiltrationMap_naturality, Category.assoc]

/-- Filtration transport commutes with an arbitrary coefficient transformation. -/
@[reassoc]
theorem boundedModelCoefficientFiltrationIso_square
    {K L : DerivedCategory.Plus C} (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelFiltrationIso e n p).hom ≫ τ.boundedModelCoefficientFiltrationMap L n p =
      τ.boundedModelCoefficientFiltrationMap K n p ≫ (G.boundedModelFiltrationIso e n p).hom :=
  τ.boundedModelCoefficientFiltrationMap_naturality e.hom n p

/-- The inverse filtration transport retains the same coefficient transformation. -/
@[reassoc]
theorem boundedModelCoefficientFiltrationIso_inverse_square
    {K L : DerivedCategory.Plus C} (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelFiltrationIso e n p).inv ≫ τ.boundedModelCoefficientFiltrationMap K n p =
      τ.boundedModelCoefficientFiltrationMap L n p ≫ (G.boundedModelFiltrationIso e n p).inv :=
  τ.boundedModelCoefficientFiltrationMap_naturality e.inv n p

/-- The associated-graded isomorphism commutes with the same coefficient maps. -/
@[reassoc]
theorem boundedModelCoefficientGradedIso_square
    {K L : DerivedCategory.Plus C} (e : K ≅ L) (n p : ℤ) :
    (F.boundedModelGradedIso e n p).hom ≫ τ.boundedModelCoefficientGradedMap L n p =
      τ.boundedModelCoefficientGradedMap K n p ≫ (G.boundedModelGradedIso e n p).hom :=
  τ.boundedModelCoefficientGradedMap_naturality e.hom n p

end CategoryTheory.NatTrans
