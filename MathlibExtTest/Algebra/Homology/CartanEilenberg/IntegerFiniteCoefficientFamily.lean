/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntCoefficientFamilyReindexing
public import MathlibExtTest.Algebra.Homology.CartanEilenberg.IntegerZeroColumnUnit
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Tactic.FinCases

/-!
# A finite coefficient diagram on an integer CE resolution

Scalar two followed by scalar three defines a three-object coefficient
diagram. Its whole spectral sequence and ordinary second-page comparison
retain the residue-four class constructed from the single-cycle projection
and injective-resolution unit. The composite reads as two, and scalar two
is noninvertible independently of the page reader. Positive columns vanish
by exactness of the native identity-functor injective-resolution computation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.CartanEilenberg.IntegerFiniteCoefficientFamily

local notation "F" => (𝟭 (ModuleCat ℤ))

private theorem identity_rightDerived_positive (n : ℕ) (X : ModuleCat.{0} ℤ) :
    IsZero ((F.rightDerived (n + 1)).obj X) := by
  let P := injectiveResolution X
  have hzero : IsZero (P.cocomplex.homology (n + 1)) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology]
    exact P.cocomplex_exactAt_succ n
  exact IsZero.of_iso hzero
    (P.isoRightDerivedObj F (n + 1) ≪≫
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (.up ℕ) (n + 1)).mapIso
        ((Functor.mapHomologicalComplexIdIso (ModuleCat.{0} ℤ) (.up ℕ)).app P.cocomplex))

variable (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt
    IntegerZeroColumnUnit.complex)
  [(F.op.mapBicomplexInt Q.bicomplex).HasTotal (.down ℤ)]

/-- The identity coefficient functor has the supplied mapped total. -/
def coefficientModel : (Q.coefficientModels (D := ModuleCat ℤ)).FullSubcategory :=
  ⟨⟨F, inferInstance⟩, inferInstance⟩

/-- Scalar multiplication defines a coefficient transformation on every module. -/
def scalarCoefficient (z : ℤ) : coefficientModel Q ⟶ coefficientModel Q :=
  ObjectProperty.homMk (ObjectProperty.homMk (z • 𝟙 F))

/-- The coefficient arrows are two and three, with their composite retained. -/
def modelDiagram : ComposableArrows (Q.coefficientModels (D := ModuleCat ℤ)).FullSubcategory 2 :=
  ComposableArrows.mk₂ (scalarCoefficient Q 2) (scalarCoefficient Q 3)

/-- The finite family uses the pointwise model witnesses of the original diagram. -/
def family : (Q.coefficientFamilyModels (D := ModuleCat ℤ) (Fin 3)).FullSubcategory :=
  ⟨modelDiagram Q ⋙ (Q.coefficientModels (D := ModuleCat ℤ)).ι,
    fun j => ((modelDiagram Q).obj j).property⟩

/-- The family consists of whole spectral sequences, with their native coefficient maps. -/
def fullDiagram : ComposableArrows
    (SpectralSequence (ModuleCat ℤ)
      (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1) 2 :=
  Q.coefficientSpectralSequenceFamilyFunctor.obj (family Q)

/-- Evaluation retains the native second-page term at the zero bidegree. -/
def pageEvaluation : SpectralSequence (ModuleCat ℤ)
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 ⥤ ModuleCat ℤ :=
  SpectralSequence.pageFunctor (ModuleCat ℤ)
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 2 (by omega) ⋙
      HomologicalComplex.eval (ModuleCat ℤ)
        (ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ)) (0, 0)

/-- The second-page diagram is evaluated from the whole spectral-sequence family. -/
def pageDiagram : ComposableArrows (ModuleCat ℤ) 2 := fullDiagram Q ⋙ pageEvaluation

/-- The first coefficient arrow on the original second-page term. -/
def two := (pageDiagram Q).map' 0 1

/-- The second coefficient arrow on the original second-page term. -/
def three := (pageDiagram Q).map' 1 2

/-- The direct arrow from the first to the last member of the finite diagram. -/
def composite := (pageDiagram Q).map' 0 2

theorem two_eq_original : two Q = IntegerZeroColumnUnit.coefficientMap Q 2 := by rfl

theorem three_eq_original : three Q = IntegerZeroColumnUnit.coefficientMap Q 3 := by rfl

theorem whole_composite :
    (fullDiagram Q).map' 0 2 = (fullDiagram Q).map' 0 1 ≫ (fullDiagram Q).map' 1 2 :=
  (fullDiagram Q).map'_comp 0 1 2

theorem page_composite : composite Q = two Q ≫ three Q :=
  (pageDiagram Q).map'_comp 0 1 2

theorem coefficient_composite :
    (modelDiagram Q).map' 0 2 = scalarCoefficient Q 6 := by
  change scalarCoefficient Q 2 ≫ scalarCoefficient Q 3 = scalarCoefficient Q 6
  apply ObjectProperty.hom_ext
  apply ObjectProperty.hom_ext
  change ((2 : ℤ) • 𝟙 F) ≫ ((3 : ℤ) • 𝟙 F) = (6 : ℤ) • 𝟙 F
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, smul_smul,
    show (2 : ℤ) * 3 = 6 by decide]

/-- The coefficient transformation two kills a nonzero residue before any CE readout. -/
theorem scalarTwo_not_isIso : ¬ IsIso (scalarCoefficient Q 2) := by
  intro h
  letI := h
  let E := (Q.coefficientModels (D := ModuleCat ℤ)).ι ⋙
    (additiveFunctor (ModuleCat ℤ) (ModuleCat ℤ)).ι ⋙
      (evaluation (ModuleCat ℤ) (ModuleCat ℤ)).obj IntegerZeroColumnUnit.coefficient
  haveI : IsIso (E.map (scalarCoefficient Q 2)) := inferInstance
  have hinj := (ModuleCat.mono_iff_injective (E.map (scalarCoefficient Q 2))).1
    (inferInstance : Mono (E.map (scalarCoefficient Q 2)))
  have hkill : E.map (scalarCoefficient Q 2) (2 : ZMod 4) =
      E.map (scalarCoefficient Q 2) (0 : ZMod 4) := by
    change (2 : ℤ) • (2 : ZMod 4) = (2 : ℤ) • (0 : ZMod 4)
    decide
  exact (by decide : (2 : ZMod 4) ≠ 0) (hinj hkill)

/-- The ordinary derived diagram uses the original cohomology object at every vertex. -/
def ordinaryDiagram : ComposableArrows (ModuleCat ℤ) 2 :=
  modelDiagram Q ⋙ Q.ordinaryCoefficientFunctor 0 0

/-- The ordinary E₂ comparison is the component of the earned family natural isomorphism. -/
def comparison : pageDiagram Q ≅ ordinaryDiagram Q :=
  (Q.secondPageCoefficientFamilyNatIso 0 0).app (family Q)

theorem ordinary_square_two :
    two Q ≫ (comparison Q).hom.app 1 =
      (comparison Q).hom.app 0 ≫ (ordinaryDiagram Q).map' 0 1 :=
  (comparison Q).hom.naturality (homOfLE (by decide : (0 : Fin 3) ≤ 1))

theorem ordinary_square_three :
    three Q ≫ (comparison Q).hom.app 2 =
      (comparison Q).hom.app 1 ≫ (ordinaryDiagram Q).map' 1 2 :=
  (comparison Q).hom.naturality (homOfLE (by decide : (1 : Fin 3) ≤ 2))

theorem ordinary_square_composite :
    composite Q ≫ (comparison Q).hom.app 2 =
      (comparison Q).hom.app 0 ≫ (ordinaryDiagram Q).map' 0 2 :=
  (comparison Q).hom.naturality (homOfLE (by decide : (0 : Fin 3) ≤ 2))

theorem two_read : IntegerZeroColumnUnit.reader Q
    (two Q (IntegerZeroColumnUnit.earlyClass Q)) = (2 : ZMod 4) := by
  rw [two_eq_original]
  exact IntegerZeroColumnUnit.coefficientTwo_read Q

theorem three_reader : three Q ≫ IntegerZeroColumnUnit.reader Q =
    IntegerZeroColumnUnit.reader Q ≫ (3 : ℤ) • 𝟙 IntegerZeroColumnUnit.coefficient := by
  rw [three_eq_original]
  exact IntegerZeroColumnUnit.coefficientMap_reader Q 3

theorem three_read : IntegerZeroColumnUnit.reader Q
    (three Q (IntegerZeroColumnUnit.earlyClass Q)) = (3 : ZMod 4) := by
  have h := congrArg (fun f => f (IntegerZeroColumnUnit.earlyClass Q)) (three_reader Q)
  have hs : (3 : ℤ) • (1 : ZMod 4) = 3 := by decide
  simpa only [ModuleCat.comp_apply, ModuleCat.hom_zsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, IntegerZeroColumnUnit.earlyClass_read, hs] using h

theorem composite_read : IntegerZeroColumnUnit.reader Q
    (composite Q (IntegerZeroColumnUnit.earlyClass Q)) = (2 : ZMod 4) := by
  have h := congrArg (fun f => f (two Q (IntegerZeroColumnUnit.earlyClass Q))) (three_reader Q)
  have hs : (3 : ℤ) • (2 : ZMod 4) = 2 := by decide
  simpa only [page_composite, ModuleCat.comp_apply, ModuleCat.hom_zsmul, ModuleCat.hom_id,
    LinearMap.smul_apply, LinearMap.id_apply, two_read, hs] using h

theorem composite_nonzero : composite Q (IntegerZeroColumnUnit.earlyClass Q) ≠ 0 := by
  intro h
  have hread := composite_read Q
  rw [h] at hread
  change (IntegerZeroColumnUnit.reader Q).hom 0 = (2 : ZMod 4) at hread
  rw [map_zero] at hread
  exact (by decide : (0 : ZMod 4) ≠ 2) hread

/-- Selecting the endpoints reindexes the same family and retains the composite coefficient arrow. -/
def endpointIndex : Fin 2 ⥤ Fin 3 :=
  ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 2))

/-- The endpoint diagram is formed using the coefficient-family reindexing functor. -/
def endpointPageDiagram : ComposableArrows (ModuleCat ℤ) 1 :=
  (Q.coefficientSpectralSequenceFamilyFunctor.obj
    ((Q.coefficientFamilyReindexFunctor endpointIndex).obj (family Q))) ⋙ pageEvaluation

theorem endpoint_arrow : (endpointPageDiagram Q).map' 0 1 = composite Q := by rfl

theorem endpoint_read : IntegerZeroColumnUnit.reader Q
    ((endpointPageDiagram Q).map' 0 1 (IntegerZeroColumnUnit.earlyClass Q)) = (2 : ZMod 4) := by
  rw [endpoint_arrow]
  exact composite_read Q

/-- Every positive column is zero, by the original ordinary E₂ computation and native resolution exactness. -/
theorem positive_columns_zero (n : ℕ) (j : Fin 3) :
    IsZero ((((fullDiagram Q).obj j).page 2).X (((n + 1 : ℕ) : ℤ), 0)) := by
  fin_cases j <;> exact IsZero.of_iso
    (identity_rightDerived_positive n (IntegerZeroColumnUnit.complex.homology 0))
      (Q.secondFamilyPageTwoDerivedIso F (n + 1) 0)

end MathlibExtTest.CartanEilenberg.IntegerFiniteCoefficientFamily
