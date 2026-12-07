/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSpectralSequence.ConvergenceEdges
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalComparison

/-!
# Quasi-isomorphisms and the truncation hypercohomology pages

The hypercohomology spectral sequence of a bounded-below derived object is
functorial in its truncation triangles. Consequently an isomorphism of derived
objects gives an isomorphism of the entire spectral sequence, with the original
maps of every page, its differential, and its successor cohomology. The inverse
page maps are obtained from the inverse derived morphism.

For complexes with specified cohomological lower bounds, a given
quasi-isomorphism supplies this derived isomorphism by localization. Its inverse
need not be represented by an inverse cochain map. Homotopic cochain maps induce
equal page maps. The second-page square identifies the forward map with
`RᵖF(Hᵠf)`, including its cohomology and ordinary-derived identifications.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "S" => F.rightDerivedFunctorPlusSpectralSequence
local notation "SM" => F.rightDerivedFunctorPlusSpectralSequenceMap
local notation "PM" => F.rightDerivedFunctorPlusSpectralSequencePageMap
local notation "shape" => (fun r ↦ ComplexShape.up' (r, 1 - r : ℤ × ℤ))

variable {K L M N : DerivedCategory.Plus C}

/-- The spectral-sequence functor uses the same maps as the truncation construction. -/
@[simp]
theorem boundedModelSpectralSequenceFunctor_map (f : K ⟶ L) :
    F.rightDerivedFunctorPlusSpectralSequenceFunctor.map f = SM f := rfl

/-- Identity maps of derived objects give identity maps of the entire sequence. -/
@[simp]
theorem boundedModelSpectralSequenceMap_id (K : DerivedCategory.Plus C) :
    SM (𝟙 K) = 𝟙 (S K) :=
  F.rightDerivedFunctorPlusSpectralSequenceFunctor.map_id K

/-- Composition retains the maps of all pages and their successor squares. -/
@[reassoc, simp]
theorem boundedModelSpectralSequenceMap_comp (f : K ⟶ L) (g : L ⟶ M) :
    SM (f ≫ g) = SM f ≫ SM g :=
  F.rightDerivedFunctorPlusSpectralSequenceFunctor.map_comp f g

/-- Identity on each page is induced by the identity derived morphism. -/
@[simp]
theorem boundedModelPageMap_id (K : DerivedCategory.Plus C) (r : ℤ) (hr : 2 ≤ r) :
    PM (𝟙 K) r hr = 𝟙 ((S K).page r hr) := by
  simpa only [rightDerivedFunctorPlusSpectralSequenceMap_hom,
    SpectralSequence.id_hom] using
    congrArg (fun t => t.hom r hr) (F.boundedModelSpectralSequenceMap_id K)

/-- Composition on each page is the composition of the given derived maps. -/
@[reassoc, simp]
theorem boundedModelPageMap_comp (f : K ⟶ L) (g : L ⟶ M)
    (r : ℤ) (hr : 2 ≤ r) :
    PM (f ≫ g) r hr = PM f r hr ≫ PM g r hr := by
  simpa only [rightDerivedFunctorPlusSpectralSequenceMap_hom,
    SpectralSequence.comp_hom] using
    congrArg (fun t => t.hom r hr) (F.boundedModelSpectralSequenceMap_comp f g)

/-- A commuting square of input morphisms gives the same square of page complexes. -/
@[reassoc]
theorem boundedModelPageMap_square (f : K ⟶ L) (g : M ⟶ N)
    (a : K ⟶ M) (b : L ⟶ N) (h : f ≫ b = a ≫ g)
    (r : ℤ) (hr : 2 ≤ r) :
    PM f r hr ≫ PM b r hr = PM a r hr ≫ PM g r hr := by
  rw [← F.boundedModelPageMap_comp, h, F.boundedModelPageMap_comp]

/-- The isomorphism of spectral sequences is the functor image of the input isomorphism. -/
def boundedModelSpectralSequenceIso (e : K ≅ L) : S K ≅ S L :=
  F.rightDerivedFunctorPlusSpectralSequenceFunctor.mapIso e

/-- Its forward map is the original spectral-sequence map. -/
@[simp]
theorem boundedModelSpectralSequenceIso_hom (e : K ≅ L) :
    (F.boundedModelSpectralSequenceIso e).hom = SM e.hom := rfl

/-- Its inverse is the map of the inverse derived morphism. -/
@[simp]
theorem boundedModelSpectralSequenceIso_inv (e : K ≅ L) :
    (F.boundedModelSpectralSequenceIso e).inv = SM e.inv := rfl

/-- The complete spectral-sequence map makes a forward and backward round trip. -/
@[simp]
theorem boundedModelSpectralSequenceMap_hom_inv (e : K ≅ L) :
    SM e.hom ≫ SM e.inv = 𝟙 (S K) :=
  (F.boundedModelSpectralSequenceIso e).hom_inv_id

/-- The reverse round trip is also the identity on the complete sequence. -/
@[simp]
theorem boundedModelSpectralSequenceMap_inv_hom (e : K ≅ L) :
    SM e.inv ≫ SM e.hom = 𝟙 (S L) :=
  (F.boundedModelSpectralSequenceIso e).inv_hom_id

/-- Evaluation of the same sequence isomorphism gives an isomorphism of page complexes. -/
def boundedModelPageIso (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) :
    (S K).page r hr ≅ (S L).page r hr :=
  (SpectralSequence.pageFunctor D shape 2 r hr).mapIso
    (F.boundedModelSpectralSequenceIso e)

@[simp]
theorem boundedModelPageIso_hom (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) :
    (F.boundedModelPageIso e r hr).hom = PM e.hom r hr := rfl

@[simp]
theorem boundedModelPageIso_inv (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) :
    (F.boundedModelPageIso e r hr).inv = PM e.inv r hr := rfl

/-- Evaluation at a bidegree keeps the same forward and inverse page components. -/
def boundedModelPageComponentIso (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    ((S K).page r hr).X (p, q) ≅ ((S L).page r hr).X (p, q) :=
  (HomologicalComplex.eval D (shape r) (p, q)).mapIso (F.boundedModelPageIso e r hr)

@[simp]
theorem boundedModelPageComponentIso_hom
    (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.boundedModelPageComponentIso e r hr p q).hom = (PM e.hom r hr).f (p, q) := rfl

@[simp]
theorem boundedModelPageComponentIso_inv
    (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.boundedModelPageComponentIso e r hr p q).inv = (PM e.inv r hr).f (p, q) := rfl

/-- Page components return to the original object after a forward and backward map. -/
@[simp]
theorem boundedModelPageComponent_hom_inv
    (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (PM e.hom r hr).f (p, q) ≫ (PM e.inv r hr).f (p, q) =
      𝟙 (((S K).page r hr).X (p, q)) :=
  (F.boundedModelPageComponentIso e r hr p q).hom_inv_id

/-- The backward and forward component maps return to the target page object. -/
@[simp]
theorem boundedModelPageComponent_inv_hom
    (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (PM e.inv r hr).f (p, q) ≫ (PM e.hom r hr).f (p, q) =
      𝟙 (((S L).page r hr).X (p, q)) :=
  (F.boundedModelPageComponentIso e r hr p q).inv_hom_id

/-- The page isomorphism commutes with the differential of degree `(r, 1-r)`. -/
@[reassoc]
theorem boundedModelPageIso_differential
    (e : K ≅ L) (r : ℤ) (hr : 2 ≤ r) (x y : ℤ × ℤ) :
    (PM e.hom r hr).f x ≫ ((S L).page r hr).d x y =
      ((S K).page r hr).d x y ≫ (PM e.hom r hr).f y :=
  (PM e.hom r hr).comm x y

/-- The same forward map commutes with the given successor-page cohomology chart. -/
@[reassoc]
theorem boundedModelPageIso_successor
    (e : K ≅ L) (r r' : ℤ) (hrr' : r + 1 = r') (hr : 2 ≤ r) (p q : ℤ) :
    HomologicalComplex.homologyMap (PM e.hom r hr) (p, q) ≫
        ((S L).iso r r' (p, q) hrr' hr).hom =
      ((S K).iso r r' (p, q) hrr' hr).hom ≫
        (PM e.hom r' (by omega)).f (p, q) :=
  (SM e.hom).comm r r' (p, q) hrr' hr

/-- The E₂ comparison reads the induced ordinary-derived map on cohomology. -/
@[reassoc]
theorem boundedModelPageIso_E2
    (e : K ≅ L) (p : ℕ) (q : ℤ) :
    (F.boundedModelPageComponentIso e 2 le_rfl p q).hom ≫
        (F.rightDerivedFunctorPlusSpectralSequenceE2Iso L p q).hom =
      (F.rightDerivedFunctorPlusSpectralSequenceE2Iso K p q).hom ≫
        (F.rightDerived p).map ((DerivedCategory.Plus.homologyFunctor C q).map e.hom) :=
  F.rightDerivedFunctorPlusSpectralSequenceE2Iso_naturality e.hom p q

section ComplexModels

variable [IsGrothendieckAbelian.{wG} C]
  {A B E : CochainComplex C ℤ}

/-- The specified cohomological lower bound is retained in the bounded derived object. -/
instance boundedComplexDerivedPlus_isGE (A : CochainComplex C ℤ)
    (b : ℤ) [A.IsGE b] : (boundedComplexDerivedPlus A b).IsGE b := by
  change (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj A)).IsGE b
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((DerivedCategory.quotientCompQhIso C).symm.app A) b

/-- A quasi-isomorphism of cohomologically bounded complexes is inverted by localization. -/
theorem boundedComplexDerivedPlusMap_isIso
    (f : A ⟶ B) [QuasiIso f] (b b' : ℤ) [A.IsGE b] [B.IsGE b'] :
    IsIso (boundedComplexDerivedPlusMap f b b') := by
  let q := HomotopyCategory.quotient C (.up ℤ)
  let Lc := (DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C)
  haveI : IsIso (Lc.map (q.map f)) := Localization.inverts Lc
    (HomotopyCategory.quasiIso C (.up ℤ)) (q.map f)
      (by rw [HomotopyCategory.quotient_map_mem_quasiIso_iff]; infer_instance)
  exact isIso_of_fully_faithful
    (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C) _

/-- This derived isomorphism is constructed from the specified cochain quasi-isomorphism. -/
def boundedComplexQuasiIso (f : A ⟶ B) [QuasiIso f]
    (b b' : ℤ) [A.IsGE b] [B.IsGE b'] :
    boundedComplexDerivedPlus A b ≅ boundedComplexDerivedPlus B b' := by
  letI := boundedComplexDerivedPlusMap_isIso f b b'
  exact asIso (boundedComplexDerivedPlusMap f b b')

@[simp]
theorem boundedComplexQuasiIso_hom (f : A ⟶ B) [QuasiIso f]
    (b b' : ℤ) [A.IsGE b] [B.IsGE b'] :
    (boundedComplexQuasiIso f b b').hom = boundedComplexDerivedPlusMap f b b' := rfl

/-- Homotopic cochain maps have equal localized bounded-derived maps. -/
theorem boundedComplexDerivedPlusMap_homotopy_eq
    {f g : A ⟶ B} (h : Homotopy f g)
    (b b' : ℤ) [A.IsGE b] [B.IsGE b'] :
    boundedComplexDerivedPlusMap f b b' = boundedComplexDerivedPlusMap g b b' := by
  apply (DerivedCategory.Plus.ι : DerivedCategory.Plus C ⥤ DerivedCategory C).map_injective
  change DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map f) =
    DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map g)
  rw [HomotopyCategory.eq_of_homotopy _ _ h]

/-- Homotopy invariance uses the given page maps rather than chosen replacement maps. -/
theorem boundedComplexPageMap_homotopy_eq
    {f g : A ⟶ B} (h : Homotopy f g)
    (b b' : ℤ) [A.IsGE b] [B.IsGE b'] (r : ℤ) (hr : 2 ≤ r) :
    PM (boundedComplexDerivedPlusMap f b b') r hr =
      PM (boundedComplexDerivedPlusMap g b b') r hr := by
  rw [boundedComplexDerivedPlusMap_homotopy_eq h b b']

/-- The bounded-model quasi-isomorphism gives the entire sequence isomorphism. -/
def boundedComplexQuasiIsoSpectralSequenceIso
    (f : A ⟶ B) [QuasiIso f] (b b' : ℤ) [A.IsGE b] [B.IsGE b'] :
    S (boundedComplexDerivedPlus A b) ≅ S (boundedComplexDerivedPlus B b') :=
  F.boundedModelSpectralSequenceIso (boundedComplexQuasiIso f b b')

/-- Its forward map is the original localized cochain map on every page. -/
@[simp]
theorem boundedComplexQuasiIsoSpectralSequenceIso_hom
    (f : A ⟶ B) [QuasiIso f] (b b' : ℤ) [A.IsGE b] [B.IsGE b'] :
    (F.boundedComplexQuasiIsoSpectralSequenceIso f b b').hom =
      SM (boundedComplexDerivedPlusMap f b b') := rfl

end ComplexModels

end CategoryTheory.Functor
