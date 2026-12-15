/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.RepresentedIntegerResidueCochainTests
public import MathlibExt.Algebra.Homology.ShortExactTwoTermResolution
public import MathlibExt.Algebra.Homology.ProjectiveRepresentableCochainHomology
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-!
# A nonprojective representable fails to preserve a quasi-isomorphism

The original short exact sequence is multiplication by six followed by
reduction `ℤ → ZMod 6`. Its native two-term augmentation, in degrees `-1` and
zero, is a quasi-isomorphism to the singleton complex on `ZMod 6`.

Applying `Hom(ZMod 6, -)` gives zero degree-zero source homology, since every
morphism `ZMod 6 → ℤ` is zero. The target degree-zero homology is the actual
endomorphism group of `ZMod 6`, containing its nonzero identity. The mapped
augmentation is therefore not a quasi-isomorphism. The integer projective
generator preserves the same original quasi-isomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.DerivedCoyoneda Opposite
open CochainComplex HomComplex RepresentedIntegerResidueCochainTests

namespace NonprojectiveRepresentableQuasiIsoTests

def multiplySix : integers ⟶ integers :=
  AddCommGrpCat.ofHom (nsmulAddMonoidHom (α := ℤ) 6)

def integerPresentation : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk multiplySix reductionHom (by
    ext a
    change ((6 • (a : ℤ) : ℤ) : ZMod 6) = 0
    norm_num [nsmul_eq_mul])

/-- Native range and kernel calculations establish the actual short exact sequence. -/
theorem integerPresentation_shortExact : integerPresentation.ShortExact where
  exact := ShortComplex.ab_exact_iff_range_eq_ker.2
    ((Int.range_nsmulAddMonoidHom 6).trans (ZMod.ker_intCastAddHom 6).symm)
  mono_f := (AddCommGrpCat.mono_iff_injective multiplySix).2 (by
    intro a b hab
    change (6 : ℕ) • (a : ℤ) = (6 : ℕ) • b at hab
    have h : 6 * (a : ℤ) = 6 * b := by simpa only [nsmul_eq_mul] using hab
    omega)
  epi_g := reductionHom_epi

def twoTerm : CochainComplex AddCommGrpCat ℤ := integerPresentation.twoTermCochain

def augmentation : twoTerm ⟶ (singleFunctor AddCommGrpCat 0).obj residues :=
  integerPresentation.twoTermCochainAugmentation

/-- The original native two-term augmentation is a quasi-isomorphism. -/
theorem augmentation_quasiIso : HomologicalComplex.QuasiIso augmentation :=
  integerPresentation.twoTermCochainAugmentation_quasiIso integerPresentation_shortExact

/-- The original degree-zero coordinate is the integer object. -/
def twoTermXZeroIso : twoTerm.X 0 ≅ integers :=
  (integerPresentation.twoTermChain).extendXIso ComplexShape.embeddingDownNat
    (i := 0) (by simp)

/-- The represented integer coordinate is a zero object. -/
theorem representedIntegers_isZero : IsZero (torsionCoefficient.obj integers) := by
  letI : Subsingleton (torsionCoefficient.obj integers) :=
    ⟨fun f g => (torsionIntegerHom_eq_zero f).trans (torsionIntegerHom_eq_zero g).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

/-- Mapping the actual native zero-degree coordinate gives a zero object. -/
theorem mappedTwoTerm_X_zero_isZero :
    IsZero (((torsionCoefficient.mapHomologicalComplex (.up ℤ)).obj twoTerm).X 0) :=
  IsZero.of_iso representedIntegers_isZero (torsionCoefficient.mapIso twoTermXZeroIso)

/-- The mapped two-term source has zero actual degree-zero homology. -/
theorem mappedTwoTerm_homology_zero_isZero :
    IsZero (((torsionCoefficient.mapHomologicalComplex (.up ℤ)).obj twoTerm).homology 0) := by
  have h : ((torsionCoefficient.mapHomologicalComplex (.up ℤ)).obj twoTerm).ExactAt 0 := by
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ (S := _) mappedTwoTerm_X_zero_isZero
  exact h.isZero_homology

/-- The mapped singleton target is computed by the actual native single-object
and homology comparisons, with target the endomorphism group of `ZMod 6`. -/
def mappedSingletonHomologyIsoEnd :
    (((torsionCoefficient.mapHomologicalComplex (.up ℤ)).obj
      ((singleFunctor AddCommGrpCat 0).obj residues)).homology 0) ≅
        torsionCoefficient.obj residues :=
  (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) 0).mapIso
      ((torsionCoefficient.mapCochainComplexSingleFunctor 0).app residues) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0
      (torsionCoefficient.obj residues)

theorem identity_residues_nonzero : (𝟙 residues : residues ⟶ residues) ≠ 0 := by
  intro h
  have h' := ConcreteCategory.congr_hom h (1 : ZMod 6)
  change (1 : ZMod 6) = 0 at h'
  norm_num at h'

/-- The actual mapped target homology contains the nonzero identity class. -/
def targetIdentityClass :
    (((torsionCoefficient.mapHomologicalComplex (.up ℤ)).obj
      ((singleFunctor AddCommGrpCat 0).obj residues)).homology 0) :=
  mappedSingletonHomologyIsoEnd.inv (𝟙 residues)

theorem targetIdentityClass_nonzero : targetIdentityClass ≠ 0 := by
  intro h
  have h' := congrArg mappedSingletonHomologyIsoEnd.hom h
  have hh : mappedSingletonHomologyIsoEnd.hom targetIdentityClass = 𝟙 residues :=
    ConcreteCategory.congr_hom mappedSingletonHomologyIsoEnd.inv_hom_id (𝟙 residues)
  rw [hh, map_zero] at h'
  exact identity_residues_nonzero h'

theorem mappedSingleton_homology_zero_not_isZero :
    ¬ IsZero (((torsionCoefficient.mapHomologicalComplex (.up ℤ)).obj
      ((singleFunctor AddCommGrpCat 0).obj residues)).homology 0) := by
  intro h
  letI := AddCommGrpCat.subsingleton_of_isZero h
  exact targetIdentityClass_nonzero (Subsingleton.elim _ _)

/-- The original quasi-isomorphism fails after this nonprojective representable. -/
theorem mappedAugmentation_not_quasiIso :
    ¬ HomologicalComplex.QuasiIso
      ((torsionCoefficient.mapHomologicalComplex (.up ℤ)).map augmentation) := by
  intro h
  letI := h
  haveI : IsIso (HomologicalComplex.homologyMap
      ((torsionCoefficient.mapHomologicalComplex (.up ℤ)).map augmentation) 0) :=
    inferInstance
  have ht := IsZero.of_iso mappedTwoTerm_homology_zero_isZero
    (asIso (HomologicalComplex.homologyMap
      ((torsionCoefficient.mapHomologicalComplex (.up ℤ)).map augmentation) 0)).symm
  exact mappedSingleton_homology_zero_not_isZero ht

/-- The same nonzero identity is present in the actual native single-source
cohomology-class group. -/
theorem residueSingleton_class_nonzero :
    (singleCohomologyIso residues ((singleFunctor AddCommGrpCat 0).obj residues) 0).hom
      targetIdentityClass ≠ 0 := by
  intro h
  let e := singleCohomologyIso residues ((singleFunctor AddCommGrpCat 0).obj residues) 0
  have h' := congrArg e.inv h
  have hh : e.inv (e.hom targetIdentityClass) = targetIdentityClass :=
    ConcreteCategory.congr_hom e.hom_inv_id targetIdentityClass
  rw [hh, map_zero] at h'
  exact targetIdentityClass_nonzero h'

/-- The failure already occurs on the actual degree-zero single-source class map. -/
theorem residueClassMap_zero_not_isIso :
    ¬ IsIso ((singleCohomologyClassFunctor residues 0).map augmentation) := by
  intro h
  letI := h
  let e := singleCohomologyIso residues twoTerm 0
  let e' := singleCohomologyIso residues ((singleFunctor AddCommGrpCat 0).obj residues) 0
  have he : HomologicalComplex.homologyMap
      ((torsionCoefficient.mapHomologicalComplex (.up ℤ)).map augmentation) 0 =
    e.hom ≫ (singleCohomologyClassFunctor residues 0).map augmentation ≫ e'.inv := by
    rw [← cancel_mono e'.hom]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact singleCohomologyIso_naturality residues augmentation 0
  haveI : IsIso (HomologicalComplex.homologyMap
      ((torsionCoefficient.mapHomologicalComplex (.up ℤ)).map augmentation) 0) := by
    rw [he]
    infer_instance
  have ht := IsZero.of_iso mappedTwoTerm_homology_zero_isZero
    (asIso (HomologicalComplex.homologyMap
      ((torsionCoefficient.mapHomologicalComplex (.up ℤ)).map augmentation) 0)).symm
  exact mappedSingleton_homology_zero_not_isZero ht

/-- The original concrete failure also proves that the residue generator is
not projective; this is a conclusion rather than a premise of the example. -/
theorem residues_not_projective : ¬ Projective residues := by
  intro h
  letI := h
  letI := augmentation_quasiIso
  have hQI : HomologicalComplex.QuasiIso
      ((torsionCoefficient.mapHomologicalComplex (.up ℤ)).map augmentation) :=
    inferInstance
  exact mappedAugmentation_not_quasiIso hQI

/-- The projective integer generator preserves this same original augmentation. -/
theorem integerGenerator_preserves_augmentation :
    HomologicalComplex.QuasiIso
      (((preadditiveCoyoneda.obj (op integers)).mapHomologicalComplex (.up ℤ)).map
        augmentation) := by
  haveI : Projective integers := by
    change Projective ((forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (ModuleCat.of ℤ ℤ))
    infer_instance
  letI := augmentation_quasiIso
  infer_instance

/-- In every integer degree, the same projective generator gives actual
isomorphisms on native single-source cohomology classes. -/
theorem integerGenerator_class_maps_isIso (n : ℤ) :
    IsIso ((singleCohomologyClassFunctor integers n).map augmentation) := by
  haveI : Projective integers := by
    change Projective ((forget₂ (ModuleCat ℤ) AddCommGrpCat).obj (ModuleCat.of ℤ ℤ))
    infer_instance
  letI := augmentation_quasiIso
  infer_instance

end NonprojectiveRepresentableQuasiIsoTests
