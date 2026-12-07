/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyBialgebra.ScalarTowerNaturality
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionIdentity
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarHomologyMapIdentity
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarTowerCategoryCoherence
public import MathlibExtTest.Algebra.Homology.HomologyBialgebra.NonflatScalarHomologyTests
public import Mathlib.Tactic

/-!
# An actual nonflat integral scalar-tower client

The received infinite cyclic group complex has projective integral
terms and flat native integral homology. Both actual scalar maps
Z → Z/4 → Z/2 are allowed without flatness hypotheses. The actual
balanced homology comparison identifies direct and successive
generator, inverse, product and coproduct classes.

An original class doubled in the intermediate native homology is
nonzero over Z/4. Its actual coefficient change to final homology is
zero. This detects the nonfaithful second stage while retaining
nonzero generators and nonzero doubled-exponent product classes.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor ModuleCat.ChangeOfRings
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

namespace HomologicalComplex.HomologyBialgebra.NonflatScalarTowerTests

open IntegralCyclicGroupTests

namespace D
export ProjectiveFlat.ScalarDiagrams
  (extendedComplex comparison comul comul_injective)
end D

namespace W
export ProjectiveFlat.TowerDiagrams
  (extendedComplex comparison directComparison comparison_direct terms_projective
    homology_flat antipode antipode_eq mul comul comul_direct leftConvolution
    rightConvolution unitCounit leftConvolution_eq_unitCounit
    rightConvolution_eq_unitCounit unitCounit_idempotent one_counit one counit)
end W

local notation "A" => ZMod 4
local notation "B" => ZMod 2

def firstScalar : ℤ →+* A := Int.castRingHom A

def secondScalar : A →+* B := ZMod.castHom (by decide : 2 ∣ 4) B

theorem compositeScalar :
    secondScalar.comp firstScalar = NonflatScalarHomologyTests.scalar := by
  ext z
  simp [firstScalar, secondScalar, NonflatScalarHomologyTests.scalar]

def sourceTermsFlat (n : ℕ) : Module.Flat ℤ (chainHopf.X.X n) :=
  HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective
    chainHopf.X chain_terms_projective n

def directIso :=
  D.comparison (secondScalar.comp firstScalar) eligible 0

def successiveIso := W.comparison firstScalar secondScalar eligible 0

def firstIso := ScalarBaseChange.scalarExtensionHomologyIso
  firstScalar chainHopf.X sourceTermsFlat chain_homology_flat 0

def secondIso := ScalarBaseChange.scalarExtensionHomologyIso secondScalar
  ((ScalarBaseChange.extension firstScalar).obj chainHopf.X)
  (ScalarBaseChange.intermediate_terms_flat firstScalar chainHopf.X sourceTermsFlat)
  (ScalarBaseChange.intermediate_homology_flat
    firstScalar chainHopf.X sourceTermsFlat chain_homology_flat) 0

/-- The actual direct final homology generator class. -/
def directClass (i : ℤ) :
    (D.extendedComplex (secondScalar.comp firstScalar) eligible).homology 0 :=
  directIso.inv ((1 : B) ⊗ₜ[ℤ,secondScalar.comp firstScalar] classOf i)

/-- The actual successive final homology generator class. -/
def successiveClass (i : ℤ) :
    (W.extendedComplex firstScalar secondScalar eligible).homology 0 :=
  successiveIso.inv ((1 : B) ⊗ₜ[A,secondScalar] ((1 : A) ⊗ₜ[ℤ,firstScalar] classOf i))

/-- The actual intermediate native homology generator class. -/
def firstClass (i : ℤ) :
    ((ScalarBaseChange.extension firstScalar).obj chainHopf.X).homology 0 :=
  firstIso.inv ((1 : A) ⊗ₜ[ℤ,firstScalar] classOf i)

@[simp] theorem directIso_class (i : ℤ) :
    directIso.hom (directClass i) =
      (1 : B) ⊗ₜ[ℤ,secondScalar.comp firstScalar] classOf i :=
  directIso.toLinearEquiv.apply_symm_apply _

@[simp] theorem successiveIso_class (i : ℤ) :
    successiveIso.hom (successiveClass i) =
      (1 : B) ⊗ₜ[A,secondScalar] ((1 : A) ⊗ₜ[ℤ,firstScalar] classOf i) :=
  successiveIso.toLinearEquiv.apply_symm_apply _

@[simp] theorem firstIso_class (i : ℤ) :
    firstIso.hom (firstClass i) = (1 : A) ⊗ₜ[ℤ,firstScalar] classOf i :=
  firstIso.toLinearEquiv.apply_symm_apply _

/-- The actual direct final class is the already received nonflat final class. -/
theorem directClass_eq (i : ℤ) : directClass i = NonflatScalarHomologyTests.classOf i := by
  simp only [directClass, directIso, compositeScalar]
  rfl

/-- Actual balanced homology cancellation retains each original group exponent. -/
theorem balanced_class (i : ℤ) :
    W.directComparison firstScalar secondScalar eligible 0 (directClass i) = successiveClass i := by
  apply successiveIso.toLinearEquiv.injective
  have h := congrArg (fun g => g (directClass i))
    (W.comparison_direct firstScalar secondScalar eligible 0)
  change successiveIso.hom
      (W.directComparison firstScalar secondScalar eligible 0 (directClass i)) =
    ((ModuleCat.ScalarBaseChange.extensionCompIso firstScalar secondScalar).hom.app
      (homologyHopf.X 0)) (directIso.hom (directClass i)) at h
  rw [directIso_class, ModuleCat.ScalarBaseChange.extensionCompIso_hom_tmul] at h
  simpa only [successiveIso_class] using h

/-- The actual final comparison is an isomorphism of native homology modules. -/
def balancedIso :
    (D.extendedComplex (secondScalar.comp firstScalar) eligible).homology 0 ≅
      (W.extendedComplex firstScalar secondScalar eligible).homology 0 :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} B) (.down ℕ) 0).mapIso
    (ScalarBaseChange.extensionCompComplexIso firstScalar secondScalar chainHopf.X)

theorem successiveClass_ne_zero (i : ℤ) : successiveClass i ≠ 0 := by
  intro h
  have q : balancedIso.hom (directClass i) = balancedIso.hom 0 := by
    simpa only [balanced_class, map_zero] using h
  have hz := balancedIso.toLinearEquiv.injective q
  rw [directClass_eq] at hz
  exact NonflatScalarHomologyTests.classOf_ne_zero i hz

theorem successiveClass_ne_class {i j : ℤ} (hij : i ≠ j) :
    successiveClass i ≠ successiveClass j := by
  intro h
  have q : balancedIso.hom (directClass i) = balancedIso.hom (directClass j) := by
    simpa only [balanced_class] using h
  have hz := balancedIso.toLinearEquiv.injective q
  rw [directClass_eq, directClass_eq] at hz
  exact NonflatScalarHomologyTests.classOf_ne_classOf hij hz

/-- The actual final native antipode gives the inverse group exponent after both extensions. -/
theorem antipode_class (i : ℤ) :
    W.antipode firstScalar secondScalar eligible 0 (successiveClass i) = successiveClass (-i) := by
  rw [W.antipode_eq]
  change successiveIso.inv
    ((ModuleCat.extendScalars secondScalar).map
      ((ModuleCat.extendScalars firstScalar).map (HopfObj.antipode (X := homologyHopf.X) 0))
      (successiveIso.hom (successiveClass i))) = _
  rw [successiveIso_class, ModuleCat.ExtendScalars.map_tmul,
    ModuleCat.ExtendScalars.map_tmul, antipode_classOf]
  rfl

/-- The actual product diagram retains the native doubled group exponent. -/
theorem mul_class (i j : ℤ) :
    W.mul firstScalar secondScalar eligible 0
      ((1 : B) ⊗ₜ[A,secondScalar]
        ((1 : A) ⊗ₜ[ℤ,firstScalar] NonflatScalarHomologyTests.sourceProductVector i j)) =
      successiveClass (i + j) := by
  change successiveIso.inv ((ModuleCat.extendScalars secondScalar).map
    ((ModuleCat.extendScalars firstScalar).map (MonObj.mul (X := homologyHopf.X) 0)) _) = _
  rw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul]
  change successiveIso.inv ((1 : B) ⊗ₜ[A,secondScalar]
    ((1 : A) ⊗ₜ[ℤ,firstScalar] product i j)) = _
  rw [product_eq_classOf]
  rfl

/-- The actual coproduct diagram retains the received grouplike coordinates after both extensions. -/
theorem comul_class (i : ℤ) :
    W.comul firstScalar secondScalar eligible 0 (successiveClass i) =
      (1 : B) ⊗ₜ[A,secondScalar]
        ((1 : A) ⊗ₜ[ℤ,firstScalar] NonflatScalarHomologyTests.sourceProductVector i i) := by
  change (ModuleCat.extendScalars secondScalar).map
    ((ModuleCat.extendScalars firstScalar).map (ComonObj.comul (X := homologyHopf.X) 0))
      (successiveIso.hom (successiveClass i)) = _
  rw [successiveIso_class, ModuleCat.ExtendScalars.map_tmul,
    ModuleCat.ExtendScalars.map_tmul, comul_classOf]
  rfl

/-- An actual intermediate coordinate detector uses native scalar extension of the received detector. -/
def firstCoordinate (i : ℤ) :
    (ModuleCat.extendScalars firstScalar).obj (homologyHopf.X 0) →ₗ[A] A := by
  letI : Algebra ℤ A := firstScalar.toAlgebra
  exact (AlgebraTensorModule.rid ℤ A A).toLinearMap.comp
    ((ModuleCat.extendScalars firstScalar).map
      (ModuleCat.ofHom (NonflatScalarHomologyTests.homologyCoordinate i))).hom

@[simp] theorem firstCoordinate_class (i j : ℤ) :
    firstCoordinate i (firstIso.hom (firstClass j)) = if i = j then 1 else 0 := by
  letI : Algebra ℤ A := firstScalar.toAlgebra
  rw [firstIso_class]
  change (AlgebraTensorModule.rid ℤ A A)
    ((ModuleCat.extendScalars firstScalar).map
      (ModuleCat.ofHom (NonflatScalarHomologyTests.homologyCoordinate i))
      ((1 : A) ⊗ₜ[ℤ,firstScalar] classOf j)) = _
  rw [ModuleCat.ExtendScalars.map_tmul, NonflatScalarHomologyTests.homologyCoordinate_classOf]
  split_ifs <;> simp [AlgebraTensorModule.rid_tmul]

theorem doubled_firstClass_ne_zero :
    (2 : A) • firstClass 1 ≠ 0 := by
  intro h
  have q := congrArg (fun z => firstCoordinate 1 (firstIso.hom z)) h
  simp only [map_smul, firstCoordinate_class, ite_true, map_zero, smul_eq_mul, mul_one] at q
  norm_num at q

/-- The actual native coefficient change from intermediate to final homology. -/
def afterFirst (z : ((ScalarBaseChange.extension firstScalar).obj chainHopf.X).homology 0) :
    (W.extendedComplex firstScalar secondScalar eligible).homology 0 :=
  secondIso.inv ((1 : B) ⊗ₜ[A,secondScalar] z)

/-- The actual second scalar extension retains the intermediate original group class. -/
theorem afterFirst_class (i : ℤ) : afterFirst (firstClass i) = successiveClass i := by
  change secondIso.inv ((1 : B) ⊗ₜ[A,secondScalar] firstClass i) =
    successiveIso.inv ((1 : B) ⊗ₜ[A,secondScalar]
      ((1 : A) ⊗ₜ[ℤ,firstScalar] classOf i))
  change _ = secondIso.inv ((ModuleCat.extendScalars secondScalar).map firstIso.inv
    ((1 : B) ⊗ₜ[A,secondScalar] ((1 : A) ⊗ₜ[ℤ,firstScalar] classOf i)))
  rw [ModuleCat.ExtendScalars.map_tmul]
  rfl

/-- The nonzero doubled intermediate homology value is annihilated by actual second-stage scalar change. -/
theorem afterFirst_doubled_zero : afterFirst ((2 : A) • firstClass 1) = 0 := by
  letI : Algebra A B := secondScalar.toAlgebra
  apply secondIso.toLinearEquiv.injective
  change secondIso.hom (secondIso.inv
      ((1 : B) ⊗ₜ[A,secondScalar] ((2 : A) • firstClass 1))) = secondIso.hom 0
  rw [secondIso.toLinearEquiv.apply_symm_apply, map_zero]
  rw [← TensorProduct.smul_tmul']
  change ((secondScalar 2 * 1 : B) ⊗ₜ[A,secondScalar] firstClass 1) = 0
  norm_num [secondScalar]

example : Projective ((W.extendedComplex firstScalar secondScalar eligible).X 0) :=
  W.terms_projective firstScalar secondScalar eligible 0

example : Module.Flat B ((W.extendedComplex firstScalar secondScalar eligible).homology 0) :=
  W.homology_flat firstScalar secondScalar eligible 0

example : W.directComparison firstScalar secondScalar eligible 0 (directClass 1) =
    successiveClass 1 := balanced_class 1

example : successiveClass 1 ≠ 0 := successiveClass_ne_zero 1

example : successiveClass 1 ≠ successiveClass (-1) := successiveClass_ne_class (by decide)

example : W.antipode firstScalar secondScalar eligible 0 (successiveClass 1) =
    successiveClass (-1) := antipode_class 1

example : W.mul firstScalar secondScalar eligible 0
    ((1 : B) ⊗ₜ[A,secondScalar]
      ((1 : A) ⊗ₜ[ℤ,firstScalar] NonflatScalarHomologyTests.sourceProductVector 1 1)) =
    successiveClass 2 ∧ successiveClass 2 ≠ 0 :=
  ⟨mul_class 1 1, successiveClass_ne_zero 2⟩

example : W.comul firstScalar secondScalar eligible 0 (successiveClass 1) =
    (1 : B) ⊗ₜ[A,secondScalar]
      ((1 : A) ⊗ₜ[ℤ,firstScalar] NonflatScalarHomologyTests.sourceProductVector 1 1) :=
  comul_class 1

example : afterFirst (firstClass 1) = successiveClass 1 ∧ successiveClass 1 ≠ 0 :=
  ⟨afterFirst_class 1, successiveClass_ne_zero 1⟩

example : (2 : A) • firstClass 1 ≠ 0 ∧ afterFirst ((2 : A) • firstClass 1) = 0 :=
  ⟨doubled_firstClass_ne_zero, afterFirst_doubled_zero⟩

example : W.leftConvolution firstScalar secondScalar eligible 0 =
    W.unitCounit firstScalar secondScalar eligible 0 ∧
    W.rightConvolution firstScalar secondScalar eligible 0 =
      W.unitCounit firstScalar secondScalar eligible 0 :=
  ⟨W.leftConvolution_eq_unitCounit firstScalar secondScalar eligible 0,
    W.rightConvolution_eq_unitCounit firstScalar secondScalar eligible 0⟩

example : W.unitCounit firstScalar secondScalar eligible 0 ≫
    W.unitCounit firstScalar secondScalar eligible 0 =
    W.unitCounit firstScalar secondScalar eligible 0 :=
  W.unitCounit_idempotent firstScalar secondScalar eligible 0

example : W.one firstScalar secondScalar eligible 0 ≫
    W.counit firstScalar secondScalar eligible 0 = 𝟙 _ :=
  W.one_counit firstScalar secondScalar eligible 0

example : ScalarBaseChange.scalarHomologyMap (RingHom.id ℤ) chainHopf.X chainHopf.X
    sourceTermsFlat chain_homology_flat sourceTermsFlat chain_homology_flat 0
      (HopfObj.antipode (X := homologyHopf.X) 0) ≫
    homologyMap (ScalarBaseChange.extensionIdComplexIso chainHopf.X).hom 0 =
    homologyMap (ScalarBaseChange.extensionIdComplexIso chainHopf.X).hom 0 ≫
      HopfObj.antipode (X := homologyHopf.X) 0 :=
  ScalarBaseChange.scalarHomologyMap_id_coherence chainHopf.X chainHopf.X
    sourceTermsFlat chain_homology_flat sourceTermsFlat chain_homology_flat 0
    (HopfObj.antipode (X := homologyHopf.X) 0)

end HomologicalComplex.HomologyBialgebra.NonflatScalarTowerTests
