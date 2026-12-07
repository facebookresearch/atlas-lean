/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntProductTotalCoefficientComparison
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalComparison

/-!
# The actual CE product total and the native bounded injective model

For an input with an actual strict lower bound on its terms, the stored CE
fields earn the product augmentation's quasi-isomorphism and the total's
K-injectivity. The native Hom-bijection comparison then gives a map from this
same total to the bounded injective model of the input's smart truncation.
It preserves both actual augmentations up to homotopy, is a homotopy
equivalence, and is natural up to homotopy for certified CE lifts.

An additive coefficient functor preserves this homotopy equivalence. When
that functor also preserves the stated product fibers, the actual mapped CE
total computes the native bounded right-derived functor. The comparison
retains its termwise coefficient augmentation and its maps in every integer
degree, and composes with the existing bounded-to-total comparison.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C] {A B : CochainComplex C ℤ}

local notation "q" => HomotopyCategory.quotient C (.up ℤ)

/-- The strict input support supplies the termwise hypothesis of the actual
CE product-augmentation theorem. -/
theorem productTotalAugmentation_quasiIso_of_isStrictlyGE
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget A.op).HasTotal
      (.down ℤ)] (b : ℤ) [A.IsStrictlyGE b] : QuasiIso Q.productTotalAugmentation :=
  Q.quasiIso_productTotalAugmentation_of_termwise_bound b
    (fun p hp => A.isZero_of_isStrictlyGE b p hp)

/-- Construct the map by the existing native Hom-bijection comparison.
The bounded target is the actual native model of the smart truncation. -/
def productTotalToNativeBounded
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget A.op).HasTotal
      (.down ℤ)] (b : ℤ) [A.IsStrictlyGE b] :
    Q.productTotalComplex ⟶ CochainComplex.nativeBoundedInjectiveModel A b := by
  letI : QuasiIso Q.productTotalAugmentation :=
    Q.productTotalAugmentation_quasiIso_of_isStrictlyGE b
  exact (Functor.canonicalModelComparison_exists (𝟙 A) Q.productTotalAugmentation
    (CochainComplex.nativeBoundedInjectiveModelUnit A b)).choose

/-- The constructed comparison retains the original CE augmentation and
the literal smart-projection/native-resolution augmentation. -/
def productTotalToNativeBounded_unitHomotopy
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget A.op).HasTotal
      (.down ℤ)] (b : ℤ) [A.IsStrictlyGE b] :
    Homotopy (Q.productTotalAugmentation ≫ productTotalToNativeBounded Q b)
      (CochainComplex.nativeBoundedInjectiveModelUnit A b) := by
  letI : QuasiIso Q.productTotalAugmentation :=
    Q.productTotalAugmentation_quasiIso_of_isStrictlyGE b
  exact (Classical.choice (Functor.canonicalModelComparison_exists (𝟙 A)
    Q.productTotalAugmentation (CochainComplex.nativeBoundedInjectiveModelUnit A b)).
      choose_spec).trans (Homotopy.ofEq (Category.id_comp _))

/-- The actual augmentation square holds in the homotopy quotient. -/
@[reassoc]
theorem productTotalToNativeBounded_unit
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget A.op).HasTotal
      (.down ℤ)] (b : ℤ) [A.IsStrictlyGE b] :
    q.map Q.productTotalAugmentation ≫ q.map (productTotalToNativeBounded Q b) =
      q.map (CochainComplex.nativeBoundedInjectiveModelUnit A b) := by
  simpa only [Functor.map_comp] using HomotopyCategory.eq_of_homotopy _ _
    (productTotalToNativeBounded_unitHomotopy Q b)

/-- Both actual augmentations are quasi-isomorphisms, so the constructed
map is a quasi-isomorphism. -/
theorem productTotalToNativeBounded_quasiIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget A.op).HasTotal
      (.down ℤ)] (b : ℤ) [A.IsStrictlyGE b] :
    QuasiIso (productTotalToNativeBounded Q b) := by
  letI : QuasiIso Q.productTotalAugmentation :=
    Q.productTotalAugmentation_quasiIso_of_isStrictlyGE b
  rw [HomologicalComplex.quasiIso_iff]
  intro n
  rw [← HomologicalComplex.quasiIsoAt_iff_comp_left Q.productTotalAugmentation,
    HomologicalComplex.quasiIsoAt_iff,
    (productTotalToNativeBounded_unitHomotopy Q b).homologyMap_eq n]
  infer_instance

/-- The earned CE K-injectivity makes the same comparison a homotopy equivalence. -/
theorem productTotalToNativeBounded_homotopyEquivalence
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget A.op).HasTotal
      (.down ℤ)] (b : ℤ) [A.IsStrictlyGE b] :
    HomologicalComplex.homotopyEquivalences C (.up ℤ) (productTotalToNativeBounded Q b) := by
  letI : Q.productTotalComplex.IsKInjective := Q.productTotalComplex_isKInjective b
    (fun p hp => A.isZero_of_isStrictlyGE b p hp)
  exact (CochainComplex.IsKInjective.quasiIso_iff _).1
    (productTotalToNativeBounded_quasiIso Q b)

/-- Two independent strict lower bounds and a certified CE lift give the
actual comparison square up to homotopy. -/
theorem productTotalToNativeBounded_naturalityHomotopy
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget A.op).HasTotal
      (.down ℤ)]
    [(CategoryTheory.CartanEilenbergResolutionInt.resolutionZeroTarget B.op).HasTotal
      (.down ℤ)] (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] :
    Nonempty (Homotopy
      (productTotalToNativeBounded P b ≫
        CochainComplex.nativeBoundedInjectiveModelMap f b b')
      (productTotalComplexMap P Q w ≫ productTotalToNativeBounded Q b')) := by
  letI : QuasiIso P.productTotalAugmentation :=
    P.productTotalAugmentation_quasiIso_of_isStrictlyGE b
  have hleft : q.map (P.productTotalAugmentation ≫
      (productTotalToNativeBounded P b ≫
        CochainComplex.nativeBoundedInjectiveModelMap f b b')) =
      q.map (f ≫ CochainComplex.nativeBoundedInjectiveModelUnit B b') := by
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc,
      productTotalToNativeBounded_unit, CochainComplex.nativeBoundedInjectiveModelMap_unit,
      Functor.map_comp]
  have hright : q.map (P.productTotalAugmentation ≫
      (productTotalComplexMap P Q w ≫ productTotalToNativeBounded Q b')) =
      q.map (f ≫ CochainComplex.nativeBoundedInjectiveModelUnit B b') := by
    rw [← Category.assoc, productTotalComplexMap_augmentation P Q f w hw,
      Category.assoc, Functor.map_comp, Functor.map_comp,
      productTotalToNativeBounded_unit, Functor.map_comp]
  exact Functor.canonicalModelComparisons_homotopic_of_augmentation_homotopies
    P.productTotalAugmentation (f ≫ CochainComplex.nativeBoundedInjectiveModelUnit B b')
    (productTotalToNativeBounded P b ≫
      CochainComplex.nativeBoundedInjectiveModelMap f b b')
    (productTotalComplexMap P Q w ≫ productTotalToNativeBounded Q b')
    (HomotopyCategory.homotopyOfEq _ _ hleft) (HomotopyCategory.homotopyOfEq _ _ hright)

section Coefficients

variable [IsGrothendieckAbelian.{wG} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Cᵒᵖ]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Dᵒᵖ]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op]

local notation "Fc" => F.mapHomologicalComplex (.up ℤ)

/-- Additivity transports the earned homotopy equivalence, without exactness of `F`. -/
theorem productTotalToNativeBounded_coefficientQuasiIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)] (b : ℤ) [A.IsStrictlyGE b] :
    QuasiIso (Fc.map (productTotalToNativeBounded Q b)) :=
  HomologicalComplex.homotopyEquivalences_le_quasiIso _ _ _
    (F.homotopyEquivalences_mapHomologicalComplex_map _
      (productTotalToNativeBounded_homotopyEquivalence Q b))

/-- The literal cochain comparison starts with the actual mapped CE product total. -/
def mappedProductTotalToNativeBounded
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] :
    F.rightMappedTotalInt A Q ⟶ Fc.obj (CochainComplex.nativeBoundedInjectiveModel A b) :=
  (productTotalCoefficientIso F Q).inv ≫ Fc.map (productTotalToNativeBounded Q b)

/-- This particular comparison is a quasi-isomorphism; no desired comparison
isomorphism or quasi-isomorphism is supplied. -/
theorem mappedProductTotalToNativeBounded_quasiIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] : QuasiIso (mappedProductTotalToNativeBounded F Q b) := by
  letI : QuasiIso (Fc.map (productTotalToNativeBounded Q b)) :=
    productTotalToNativeBounded_coefficientQuasiIso F Q b
  dsimp only [mappedProductTotalToNativeBounded]
  infer_instance

/-- The actual CE coefficient augmentation and native bounded-model augmentation
agree through this comparison up to the earned coefficient homotopy. -/
def mappedProductTotalToNativeBounded_unitHomotopy
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] :
    Homotopy (Q.mappedProductTotalAugmentation F ≫ mappedProductTotalToNativeBounded F Q b)
      (Fc.map (CochainComplex.nativeBoundedInjectiveModelUnit A b)) := by
  simpa only [mappedProductTotalToNativeBounded, ← Category.assoc,
    productTotalCoefficientIso_inv_augmentation, ← Functor.map_comp] using
    F.mapHomotopy (productTotalToNativeBounded_unitHomotopy Q b)

/-- The two maps between actual mapped CE/native bounded models are homotopic
for the original certified map and its original augmentations. -/
theorem mappedProductTotalToNativeBounded_naturalityHomotopy
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] :
    Nonempty (Homotopy
      (mappedProductTotalComplexMap F P Q w ≫ mappedProductTotalToNativeBounded F Q b')
      (mappedProductTotalToNativeBounded F P b ≫
        Fc.map (CochainComplex.nativeBoundedInjectiveModelMap f b b'))) := by
  obtain ⟨h⟩ := productTotalToNativeBounded_naturalityHomotopy P Q f w hw b b'
  refine ⟨?_⟩
  simpa only [mappedProductTotalToNativeBounded, ← Category.assoc,
    productTotalCoefficientIso_inv_naturality, Functor.map_comp, Category.assoc] using
    (F.mapHomotopy h.symm).compLeft (productTotalCoefficientIso F P).inv

/-- Native cohomology of the actual constructed comparison, in every integer degree. -/
def mappedProductTotalNativeBoundedCohomologyIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n : ℤ) :
    (F.rightMappedTotalInt A Q).homology n ≅
      (Fc.obj (CochainComplex.nativeBoundedInjectiveModel A b)).homology n := by
  letI : QuasiIso (mappedProductTotalToNativeBounded F Q b) :=
    mappedProductTotalToNativeBounded_quasiIso F Q b
  exact asIso (HomologicalComplex.homologyMap (mappedProductTotalToNativeBounded F Q b) n)

/-- The literal mapped augmentation reads the same native bounded-model augmentation. -/
@[reassoc]
theorem mappedProductTotalNativeBoundedCohomologyIso_unit
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n : ℤ) :
    HomologicalComplex.homologyMap (Q.mappedProductTotalAugmentation F) n ≫
        (mappedProductTotalNativeBoundedCohomologyIso F Q b n).hom =
      HomologicalComplex.homologyMap
        (Fc.map (CochainComplex.nativeBoundedInjectiveModelUnit A b)) n := by
  change HomologicalComplex.homologyMap (Q.mappedProductTotalAugmentation F) n ≫
    HomologicalComplex.homologyMap (mappedProductTotalToNativeBounded F Q b) n = _
  rw [← HomologicalComplex.homologyMap_comp]
  exact (mappedProductTotalToNativeBounded_unitHomotopy F Q b).homologyMap_eq n

/-- This computes the native bounded right-derived functor on the original input. -/
def mappedProductTotalBoundedCohomologyIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n : ℤ) :
    (F.rightMappedTotalInt A Q).homology n ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (Functor.boundedComplexDerivedPlus A b)) :=
  mappedProductTotalNativeBoundedCohomologyIso F Q b n ≪≫
    F.rightDerivedFunctorPlusBoundedModelCohomologyIso A b n

/-- The CE augmentation followed by model agreement is the actual native
bounded coefficient unit, as an equality of morphisms. -/
@[reassoc]
theorem mappedProductTotalBoundedCohomologyIso_unit
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n : ℤ) :
    HomologicalComplex.homologyMap (Q.mappedProductTotalAugmentation F) n ≫
        (mappedProductTotalBoundedCohomologyIso F Q b n).hom =
      F.rightDerivedFunctorPlusBoundedComplexCohomologyUnit A b n := by
  dsimp only [mappedProductTotalBoundedCohomologyIso, Iso.trans_hom,
    Functor.rightDerivedFunctorPlusBoundedComplexCohomologyUnit]
  rw [← Category.assoc, mappedProductTotalNativeBoundedCohomologyIso_unit]

/-- The bounded-to-total chart is the existing natural comparison on this same input. -/
def mappedProductTotalCanonicalCohomologyIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n : ℤ) :
    (F.rightMappedTotalInt A Q).homology n ≅
      (DerivedCategory.homologyFunctor D n).obj
        ((F.canonicalTotalRightDerivedOnPlus).obj (Functor.boundedComplexDerivedPlus A b)) :=
  mappedProductTotalBoundedCohomologyIso F Q b n ≪≫
    F.rightDerivedFunctorPlusTotalCohomologyIso (Functor.boundedComplexDerivedPlus A b) n

/-- The literal coefficient augmentation gives the original canonical total unit. -/
@[reassoc]
theorem mappedProductTotalCanonicalCohomologyIso_unit
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n : ℤ) :
    HomologicalComplex.homologyMap (Q.mappedProductTotalAugmentation F) n ≫
        (mappedProductTotalCanonicalCohomologyIso F Q b n).hom =
      F.canonicalDerivedCoefficientCohomologyUnit A n := by
  dsimp only [mappedProductTotalCanonicalCohomologyIso, Iso.trans_hom]
  rw [← Category.assoc, mappedProductTotalBoundedCohomologyIso_unit]
  exact F.rightDerivedFunctorPlusBoundedComplexCohomologyUnit_total A b n

/-- Cohomology of the actual comparison square preserves both independent bounds. -/
@[reassoc]
theorem mappedProductTotalNativeBoundedCohomologyIso_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n ≫
        (mappedProductTotalNativeBoundedCohomologyIso F Q b' n).hom =
      (mappedProductTotalNativeBoundedCohomologyIso F P b n).hom ≫
        HomologicalComplex.homologyMap
          (Fc.map (CochainComplex.nativeBoundedInjectiveModelMap f b b')) n := by
  obtain ⟨h⟩ := mappedProductTotalToNativeBounded_naturalityHomotopy F P Q f w hw b b'
  simpa only [mappedProductTotalNativeBoundedCohomologyIso, asIso_hom,
    HomologicalComplex.homologyMap_comp] using h.homologyMap_eq n

/-- The actual mapped CE lift reads the native bounded derived input map. -/
@[reassoc]
theorem mappedProductTotalBoundedCohomologyIso_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n ≫
        (mappedProductTotalBoundedCohomologyIso F Q b' n).hom =
      (mappedProductTotalBoundedCohomologyIso F P b n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map (Functor.boundedComplexDerivedPlusMap f b b')) := by
  dsimp only [mappedProductTotalBoundedCohomologyIso, Iso.trans_hom]
  rw [← Category.assoc, mappedProductTotalNativeBoundedCohomologyIso_naturality
    F P Q f w hw b b' n, Category.assoc,
    Functor.rightDerivedFunctorPlusBoundedModelCohomologyIso_naturality,
    ← Category.assoc]

/-- The same actual CE lift reads the existing canonical total derived input map. -/
@[reassoc]
theorem mappedProductTotalCanonicalCohomologyIso_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] (n : ℤ) :
    HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n ≫
        (mappedProductTotalCanonicalCohomologyIso F Q b' n).hom =
      (mappedProductTotalCanonicalCohomologyIso F P b n).hom ≫
        (DerivedCategory.homologyFunctor D n).map
          (F.canonicalTotalRightDerivedOnPlus.map
            (Functor.boundedComplexDerivedPlusMap f b b')) := by
  dsimp only [mappedProductTotalCanonicalCohomologyIso, Iso.trans_hom]
  rw [← Category.assoc, mappedProductTotalBoundedCohomologyIso_naturality
    F P Q f w hw b b' n, Category.assoc,
    Functor.rightDerivedFunctorPlusTotalCohomologyIso_naturality,
    ← Category.assoc]

/-- The native opposite-homology chart retains the original induced right
hyper-derived map, rather than merely its object type. -/
@[reassoc]
theorem rightMappedTotalHomologyIsoInt_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (w : Q.bicomplex ⟶ P.bicomplex) (n : ℤ) :
    HomologicalComplex.homologyMap (mappedProductTotalComplexMap F P Q w) n ≫
        (F.rightMappedTotalHomologyIsoInt B Q n).hom =
      (F.rightMappedTotalHomologyIsoInt A P n).hom ≫
        F.rightHyperDerivedBicomplexMapInt P Q w n := by
  have h := HomologicalComplex.homologyOp_hom_naturality
    (mappedProductTotalComplexMap F P Q w) n
  simpa only [Functor.rightMappedTotalHomologyIsoInt,
    Functor.rightHyperDerivedBicomplexMapInt, Functor.leftHyperDerivedBicomplexMapInt,
    HomologicalComplex.homologyUnop, unop_comp, Quiver.Hom.unop_op] using
    (congrArg (fun g => g.unop) h).symm

/-- The original section-5.7 right hyper-derived object, with its native
opposite-homology chart, computes the bounded right-derived value. -/
def rightHyperDerivedBoundedComparisonIso
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n : ℤ) :
    F.rightHyperDerivedOfInt A Q n ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj (Functor.boundedComplexDerivedPlus A b)) :=
  (F.rightMappedTotalHomologyIsoInt A Q n).symm ≪≫
    mappedProductTotalBoundedCohomologyIso F Q b n

/-- The original mapped CE augmentation, read in the original right
hyper-derived object, is the actual cohomology map of that augmentation. -/
def rightHyperDerivedAugmentationMapInt
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)] (n : ℤ) :
    (Fc.obj A).homology n ⟶ F.rightHyperDerivedOfInt A Q n :=
  HomologicalComplex.homologyMap (Q.mappedProductTotalAugmentation F) n ≫
    (F.rightMappedTotalHomologyIsoInt A Q n).hom

/-- The original hyper-derived augmentation is the native bounded unit
under the constructed model comparison. -/
@[reassoc]
theorem rightHyperDerivedBoundedComparisonIso_unit
    (Q : InjectiveCartanEilenbergResolutionInt A)
    [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (b : ℤ) [A.IsStrictlyGE b] (n : ℤ) :
    rightHyperDerivedAugmentationMapInt F Q n ≫
        (rightHyperDerivedBoundedComparisonIso F Q b n).hom =
      F.rightDerivedFunctorPlusBoundedComplexCohomologyUnit A b n := by
  dsimp only [rightHyperDerivedAugmentationMapInt, rightHyperDerivedBoundedComparisonIso,
    Iso.trans_hom, Iso.symm_hom]
  rw [Category.assoc, Iso.hom_inv_id_assoc]
  exact mappedProductTotalBoundedCohomologyIso_unit F Q b n

/-- The original induced section-5.7 map is natural for the same native
bounded derived input map, with independent source and target bounds. -/
@[reassoc]
theorem rightHyperDerivedBoundedComparisonIso_naturality
    (P : InjectiveCartanEilenbergResolutionInt A)
    (Q : InjectiveCartanEilenbergResolutionInt B)
    [P.bicomplex.HasTotal (.down ℤ)] [Q.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]
    (f : A ⟶ B) (w : Q.bicomplex ⟶ P.bicomplex)
    (hw : colZeroMap w ≫ P.aug = Q.aug ≫
      (HomologicalComplex.opFunctor C (.up ℤ)).map f.op)
    (b b' : ℤ) [A.IsStrictlyGE b] [B.IsStrictlyGE b'] (n : ℤ) :
    F.rightHyperDerivedBicomplexMapInt P Q w n ≫
        (rightHyperDerivedBoundedComparisonIso F Q b' n).hom =
      (rightHyperDerivedBoundedComparisonIso F P b n).hom ≫
        (DerivedCategory.Plus.homologyFunctor D n).map
          (F.rightDerivedFunctorPlus.map (Functor.boundedComplexDerivedPlusMap f b b')) := by
  apply (cancel_epi (F.rightMappedTotalHomologyIsoInt A P n).hom).1
  dsimp only [rightHyperDerivedBoundedComparisonIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, ← rightMappedTotalHomologyIsoInt_naturality,
    Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact mappedProductTotalBoundedCohomologyIso_naturality F P Q f w hw b b' n

end Coefficients

end CochainComplex.InjectiveCartanEilenbergResolutionInt
