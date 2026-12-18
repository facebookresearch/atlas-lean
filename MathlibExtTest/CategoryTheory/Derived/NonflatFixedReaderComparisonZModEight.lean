/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderCoefficientClasses
public import MathlibExtTest.CategoryTheory.Derived.RelativeTensorAcyclicZModEight
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# A nonfaithful tensor reader of genuine quasi-isomorphism-localized comparisons

Use the actual quasi-isomorphism localization of integer cochain complexes and
the original constant integer coefficient functor. The scalar-eight original
coefficient has a nonzero relative derived comparison, detected by the native
identity target resolution at the original acyclic integral eight-complex.

After the native tensor reader with $\operatorname{ZMod}8$, its comparison
agrees with the zero comparison. This is proved on every original native target
resolution value using the actual scalar-eight tensor map. The reader is not
assumed faithful or exact, and the original comparison remains nonzero.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits MonoidalCategory
open MathlibExtTest.RelativeTensorAcyclicZModEight
open scoped ZeroObject TensorProduct

namespace MathlibExtTest.NonflatFixedReaderComparisonZModEight

/-- **The original category is the native integer cochain category in natural degrees.**
It contains the actual nonsplit acyclic integral eight-complex.

Source: derived here. -/
abbrev complexes := CochainComplex (ModuleCat.{0} ℤ) ℕ

/-- **The original weak maps are the native quasi-isomorphisms.**
The localization and native resolutions below retain this actual weak class.

Source: derived here. -/
abbrev weak := HomologicalComplex.quasiIso (ModuleCat.{0} ℤ) (ComplexShape.up ℕ)

/-- **The original coefficient functor is constant at the integer module.**
Its maps are identities, so original structural derivability is earned on the native weak class.

Source: derived here. -/
abbrev integersCoefficient := (Functor.const complexes).obj integers

private abbrev L := weak.Q
private abbrev Φ := LocalizerMorphism.id weak
private abbrev ω := (Functor.rightUnitor L) ≪≫ (Functor.leftUnitor L).symm

private lemma coefficient_derives : Φ.Derives integersCoefficient := by
  intro X Y f hf
  change IsIso (𝟙 integers)
  infer_instance

private lemma coefficient_hasRF : integersCoefficient.HasRightDerivedFunctor weak := by
  letI : integersCoefficient.HasPointwiseRightDerivedFunctor weak :=
    coefficient_derives.hasPointwiseRightDerivedFunctor
  infer_instance

/-- **The original scalar coefficient retains the native source and target unitors.**
For $k\in\mathbb N$, use the constant natural transformation $k$ times the
integer identity, between the original identity-reader coefficient endpoints.

Source: derived here. -/
def originalScalarCoefficient (k : ℕ) :
    integersCoefficient ⋙ 𝟭 (ModuleCat.{0} ℤ) ⟶
      (LocalizerMorphism.id weak).functor ⋙ integersCoefficient :=
  (Functor.rightUnitor integersCoefficient).hom ≫
    (Functor.const complexes).map (k • 𝟙 integers) ≫
      (Functor.leftUnitor integersCoefficient).inv

local instance : integersCoefficient.HasRightDerivedFunctor weak := by
  exact coefficient_hasRF

/-- **The actual scalar relative comparison uses original quasi-isomorphism-derived units.**
The native pointwise-to-total bridge and original constant structural witness
earn the coefficient's right-derived functor. Its original-unit relative descent
uses the actual identity localization square, without a desired comparison premise.

Source: derived here. -/
def scalarRelativeComparison (k : ℕ) :
    integersCoefficient.totalRightDerived weak.Q weak ⋙ 𝟭 (ModuleCat.{0} ℤ) ⟶
      𝟭 weak.Localization ⋙ integersCoefficient.totalRightDerived weak.Q weak := by
  letI : integersCoefficient.HasRightDerivedFunctor weak := coefficient_hasRF
  exact relativeRightDerivedMap Φ L L (𝟭 _) ω (𝟭 (ModuleCat.{0} ℤ))
    (integersCoefficient.totalRightDerivedUnit L weak) (originalScalarCoefficient k)
    Φ coefficient_derives (integersCoefficient.totalRightDerivedUnit L weak)

/-- **The original scalar-eight and zero relative comparisons are distinct.**
The complete native-resolution equality test at the actual acyclic integral
eight-complex and its identity target resolution would identify multiplication
by eight and zero on the integer coefficient. Evaluating at one contradicts that equality.

Source: derived here. -/
theorem scalarEight_relativeComparison_ne_zeroComparison :
    scalarRelativeComparison 8 ≠ scalarRelativeComparison 0 := by
  intro heq
  letI : integersCoefficient.HasRightDerivedFunctor weak := coefficient_hasRF
  have hm := (fixedReaderRelativeDerivedMap_eq_iff_nativeResolutionValues
    Φ L L (𝟭 _) ω integersCoefficient integersCoefficient (𝟭 (ModuleCat.{0} ℤ))
    Φ coefficient_derives Φ coefficient_derives
    (originalScalarCoefficient 8) (originalScalarCoefficient 0)).1 heq
  let R : Φ.RightResolution originalComplex :=
    LocalizerMorphism.RightResolution.mk (𝟙 originalComplex) (weak.id_mem _)
  have hx := hm originalComplex R
  have h8 : (8 : ℤ) = 0 := by
    simpa [originalScalarCoefficient, Functor.rightUnitor, Functor.leftUnitor,
      ModuleCat.comp_apply, nsmul_eq_mul] using
      congrArg (fun f : integers ⟶ integers => f (1 : ℤ)) hx
  exact (by decide : (8 : ℤ) ≠ 0) h8

/-- **The nonflat tensor reader identifies the two actual relative comparisons.**
Every original native target-resolution value has constant integer target maps.
Tensoring its scalar-eight value gives the actual zero tensor map. The further-reader
resolution criterion proves equality of the postread relative comparisons.
It does not infer equality of the original comparisons or faithfulness of tensoring.

Source: derived here. -/
theorem tensor_scalarEight_relativeComparison_eq_zeroComparison :
    whiskerRight (scalarRelativeComparison 8) tensorEight =
      whiskerRight (scalarRelativeComparison 0) tensorEight := by
  letI : integersCoefficient.HasRightDerivedFunctor weak := coefficient_hasRF
  apply (fixedReaderFurtherReader_eq_iff_nativeResolutionValues
    Φ L L (𝟭 _) ω integersCoefficient integersCoefficient (𝟭 (ModuleCat.{0} ℤ))
    Φ coefficient_derives Φ coefficient_derives
    (originalScalarCoefficient 8) (originalScalarCoefficient 0) tensorEight).2
  intro I R
  simpa [originalScalarCoefficient, Functor.rightUnitor, Functor.leftUnitor,
    Category.id_comp, Category.comp_id] using tensor_multiplyEight_zero

/-- **The nonflat reader loses a genuinely nonzero original relative-comparison distinction.**
The original scalar-eight and zero comparisons differ, while their actual tensor
images agree. Both statements concern the same original quasi-isomorphism-localized
units and native resolution coefficient maps, without a supplied nonzero-class premise.

Source: derived here. -/
theorem nonflat_reader_does_not_reflect_relativeComparison_equality :
    scalarRelativeComparison 8 ≠ scalarRelativeComparison 0 ∧
      whiskerRight (scalarRelativeComparison 8) tensorEight =
        whiskerRight (scalarRelativeComparison 0) tensorEight :=
  ⟨scalarEight_relativeComparison_ne_zeroComparison,
    tensor_scalarEight_relativeComparison_eq_zeroComparison⟩

/-- **The original scalar-eight comparison is noninvertible, as well as nonzero.**
The native model criterion at the identity target resolution would make
multiplication by eight an isomorphism of the integer module. Its surjectivity
would put one in the eight-multiple image, which is contradicted after the
original quotient to $\operatorname{ZMod}8$.

Source: derived here. -/
theorem scalarEight_relativeComparison_not_isIso :
    ¬ IsIso (scalarRelativeComparison 8) := by
  intro hi
  letI : integersCoefficient.HasRightDerivedFunctor weak := coefficient_hasRF
  have hm := (fixedReaderRelativeDerivedMap_isIso_iff_nativeResolutionValues
    Φ L L (𝟭 _) ω integersCoefficient integersCoefficient (𝟭 (ModuleCat.{0} ℤ))
    Φ coefficient_derives Φ coefficient_derives (originalScalarCoefficient 8)
    (𝟭 (ModuleCat.{0} ℤ))).1 hi
  let R : Φ.RightResolution originalComplex :=
    LocalizerMorphism.RightResolution.mk (𝟙 originalComplex) (weak.id_mem _)
  have h8 := hm originalComplex R
  have hmul : IsIso multiplyEight := by
    simpa [originalScalarCoefficient, Functor.rightUnitor, Functor.leftUnitor,
      Category.id_comp, Category.comp_id, multiplyEight] using h8
  letI : IsIso multiplyEight := hmul
  have hs : Function.Surjective multiplyEight := (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨x, hx⟩ := hs (1 : ℤ)
  have hq := congrArg (fun z : ℤ => quotientEight z) hx
  have h01 : (0 : ZMod 8) = 1 := by
    have hz := congrArg (fun f : integers ⟶ residue => f x) multiplyEight_comp_quotientEight
    simpa [ModuleCat.comp_apply] using hz.symm.trans hq
  exact (by decide : (0 : ZMod 8) ≠ 1) h01

/-- **The original coefficient-one comparison is an actual isomorphism.**
Every native target-resolution value is the identity of the integer coefficient.
The original global model criterion therefore earns the whole comparison
isomorphism, without supplying its desired invertibility as a premise.

Source: derived here. -/
theorem scalarOne_relativeComparison_isIso : IsIso (scalarRelativeComparison 1) := by
  letI : integersCoefficient.HasRightDerivedFunctor weak := coefficient_hasRF
  apply (fixedReaderRelativeDerivedMap_isIso_iff_nativeResolutionValues
    Φ L L (𝟭 _) ω integersCoefficient integersCoefficient (𝟭 (ModuleCat.{0} ℤ))
    Φ coefficient_derives Φ coefficient_derives (originalScalarCoefficient 1)
    (𝟭 (ModuleCat.{0} ℤ))).2
  intro I R
  simpa [originalScalarCoefficient, Functor.rightUnitor, Functor.leftUnitor,
    Category.id_comp, Category.comp_id] using (inferInstance : IsIso (𝟙 integers))

end MathlibExtTest.NonflatFixedReaderComparisonZModEight
