/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyBialgebra.ScalarHomologyNaturality
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarExtensionPureFunctor
public import MathlibExt.Algebra.Homology.HomologicalComplex.ScalarCoefficientCompatibility
public import MathlibExtTest.Algebra.Homology.HomologyBialgebra.IntegralCyclicGroupTests
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Tactic

/-!
# Nonflat integral scalar change of actual homology Hopf diagrams

The existing infinite cyclic group client supplies an actual chain
Hopf object with projective terms and flat native integral homology.
Reduction to integers modulo two is not flat. Nevertheless the
earned S-linear comparison gives its actual extended native homology.

Coordinate detectors prove that a generator remains nonzero and
distinct from its inverse class. The actual extended homology
antipode, square and coproduct retain their canonical source values.
The original nonzero multiplication-by-two homology endomorphism
becomes zero, exhibiting the genuine kernel of scalar base change.
The arbitrary-coefficient comparison also receives reduction from
integers modulo four to integers modulo two.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct ModuleCat.UniverseTensor ModuleCat.ChangeOfRings
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

namespace HomologicalComplex.HomologyBialgebra.NonflatScalarHomologyTests

open IntegralCyclicGroupTests

namespace D
export ProjectiveFlat.ScalarDiagrams
  (extendedComplex comparison extended_terms_projective extended_homology_flat
    antipode antipode_comp_comparison mul comul comul_injective leftConvolution
    rightConvolution unitCounit leftConvolution_eq_unitCounit
    rightConvolution_eq_unitCounit unitCounit_idempotent)
end D

local notation "S" => ZMod 2

def scalar : ℤ →+* S := Int.castRingHom S

/-- The actual reduction scalar module is nonflat over the integers. -/
theorem scalar_not_flat : ¬ Module.Flat ℤ S := by
  intro h
  letI := h
  have hi : Function.Injective (fun x : S => (2 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular (by simp : IsRegular (2 : ℤ))
  have hz : (2 : ℤ) • (1 : S) = (2 : ℤ) • (0 : S) := by norm_num
  exact one_ne_zero (hi hz)

def comparison :
    (D.extendedComplex scalar eligible).homology 0 ≅
      (ModuleCat.extendScalars scalar).obj (homologyHopf.X 0) :=
  D.comparison scalar eligible 0

/-- The actual extended generator class uses the earned native comparison inverse. -/
def classOf (i : ℤ) : (D.extendedComplex scalar eligible).homology 0 :=
  comparison.inv ((1 : S) ⊗ₜ[ℤ,scalar] IntegralCyclicGroupTests.classOf i)

/-- An actual integral coordinate detector on the native source free module. -/
def basisCoordinate (i : ℤ) : chainHopf.X.X 0 →ₗ[ℤ] ℤ where
  toFun z := (z (γ i)).down
  map_add' _ _ := rfl
  map_smul' r z := by
    change ((ULift.up r : ULift.{0} ℤ) * z (γ i)).down = r * (z (γ i)).down
    rfl

/-- Native degree-zero homology supplies the actual integral homology coordinate detector. -/
def homologyCoordinate (i : ℤ) : homologyHopf.X 0 →ₗ[ℤ] ℤ :=
  (basisCoordinate i).comp degreeIso.toLinearEquiv.toLinearMap

@[simp] theorem homologyCoordinate_classOf (i j : ℤ) :
    homologyCoordinate i (IntegralCyclicGroupTests.classOf j) = if i = j then 1 else 0 := by
  change basisCoordinate i (degreeIso.hom (IntegralCyclicGroupTests.classOf j)) = _
  rw [degreeIso_classOf]
  simp [basisCoordinate, basis, ModuleCat.freeMk, γ, eq_comm]

/-- The actual S-linear extension of the source coordinate detector. -/
def extendedCoordinate (i : ℤ) :
    (ModuleCat.extendScalars scalar).obj (homologyHopf.X 0) →ₗ[S] S := by
  letI : Algebra ℤ S := scalar.toAlgebra
  exact (AlgebraTensorModule.rid ℤ S S).toLinearMap.comp
    ((ModuleCat.extendScalars scalar).map (ModuleCat.ofHom (homologyCoordinate i))).hom

@[simp] theorem comparison_classOf (i : ℤ) :
    comparison.hom (classOf i) = (1 : S) ⊗ₜ[ℤ,scalar] IntegralCyclicGroupTests.classOf i :=
  comparison.toLinearEquiv.apply_symm_apply _

/-- Each extended actual class retains its actual coefficient coordinate. -/
theorem extendedCoordinate_classOf (i j : ℤ) :
    extendedCoordinate i (comparison.hom (classOf j)) = if i = j then 1 else 0 := by
  letI : Algebra ℤ S := scalar.toAlgebra
  rw [comparison_classOf]
  change (AlgebraTensorModule.rid ℤ S S)
    ((ModuleCat.extendScalars scalar).map (ModuleCat.ofHom (homologyCoordinate i))
      ((1 : S) ⊗ₜ[ℤ,scalar] IntegralCyclicGroupTests.classOf j)) = _
  rw [ModuleCat.ExtendScalars.map_tmul, homologyCoordinate_classOf]
  split_ifs <;> simp [AlgebraTensorModule.rid_tmul]

theorem classOf_ne_zero (i : ℤ) : classOf i ≠ 0 := by
  intro h
  have q := congrArg (fun z => extendedCoordinate i (comparison.hom z)) h
  rw [extendedCoordinate_classOf] at q
  simp only [ite_true, map_zero] at q
  exact one_ne_zero q

theorem classOf_ne_classOf {i j : ℤ} (hij : i ≠ j) : classOf i ≠ classOf j := by
  intro h
  have q := congrArg (fun z => extendedCoordinate i (comparison.hom z)) h
  rw [extendedCoordinate_classOf, extendedCoordinate_classOf] at q
  simp only [ite_true, if_neg hij] at q
  exact one_ne_zero q

/-- The actual scalar-extended native homology antipode sends a class to its inverse. -/
theorem antipode_classOf (i : ℤ) :
    D.antipode scalar eligible 0 (classOf i) = classOf (-i) := by
  apply comparison.toLinearEquiv.injective
  have h := congrArg (fun g => g (classOf i))
    (D.antipode_comp_comparison scalar eligible 0)
  change comparison.hom (D.antipode scalar eligible 0 (classOf i)) =
    (ModuleCat.extendScalars scalar).map
      (HopfObj.antipode (X := homologyHopf.X) 0) (comparison.hom (classOf i)) at h
  rw [comparison_classOf, ModuleCat.ExtendScalars.map_tmul,
    IntegralCyclicGroupTests.antipode_classOf] at h
  simpa only [comparison_classOf] using h

def sourceProductVector (i j : ℤ) :
    ((homologyHopf.X ⊗ homologyHopf.X) 0) :=
  GradedObject.Monoidal.ιTensorObj homologyHopf.X homologyHopf.X 0 0 0 rfl
    (IntegralCyclicGroupTests.classOf i ⊗ₜ[ℤ] IntegralCyclicGroupTests.classOf j)

/-- The actual scalar multiplication diagram has the actual doubled exponent value. -/
theorem mul_classOf (i j : ℤ) :
    D.mul scalar eligible 0 ((1 : S) ⊗ₜ[ℤ,scalar] sourceProductVector i j) = classOf (i + j) := by
  change comparison.inv ((ModuleCat.extendScalars scalar).map
    (MonObj.mul (X := homologyHopf.X) 0)
      ((1 : S) ⊗ₜ[ℤ,scalar] sourceProductVector i j)) = _
  rw [ModuleCat.ExtendScalars.map_tmul]
  change comparison.inv ((1 : S) ⊗ₜ[ℤ,scalar] IntegralCyclicGroupTests.product i j) = _
  rw [product_eq_classOf]
  rfl

/-- The actual scalar coproduct diagram remains grouplike on the extended source classes. -/
theorem comul_classOf (i : ℤ) :
    D.comul scalar eligible 0 (classOf i) =
      (1 : S) ⊗ₜ[ℤ,scalar] sourceProductVector i i := by
  change (ModuleCat.extendScalars scalar).map (ComonObj.comul (X := homologyHopf.X) 0)
    (comparison.hom (classOf i)) = _
  rw [comparison_classOf, ModuleCat.ExtendScalars.map_tmul, IntegralCyclicGroupTests.comul_classOf]
  rfl

theorem comul_classOf_ne_zero (i : ℤ) : D.comul scalar eligible 0 (classOf i) ≠ 0 := by
  intro h
  apply classOf_ne_zero i
  exact D.comul_injective scalar eligible 0 (by simpa only [map_zero] using h)

/-- Actual reduction of arbitrary coefficient modules from modulus four to modulus two. -/
def coefficientReduction : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom
    { toFun := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
      map_add' := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).map_add
      map_smul' := fun r x => by
        change (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) (r • x) =
          r • (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) x
        exact map_zsmul _ _ _ }

def termsFlat (n : ℕ) : Module.Flat ℤ (chainHopf.X.X n) :=
  HomologyCoalgebra.ProjectiveFlat.terms_flat_of_projective chainHopf.X chain_terms_projective n

example : Projective ((D.extendedComplex scalar eligible).X 0) :=
  D.extended_terms_projective scalar eligible 0

example : ¬ Module.Flat ℤ S := scalar_not_flat

example : Module.Flat S ((D.extendedComplex scalar eligible).homology 0) :=
  D.extended_homology_flat scalar eligible 0

example : classOf 1 ≠ 0 := classOf_ne_zero 1

example : classOf 1 ≠ classOf (-1) := classOf_ne_classOf (by decide)

example : D.antipode scalar eligible 0 (classOf 1) = classOf (-1) := antipode_classOf 1

example : D.mul scalar eligible 0 ((1 : S) ⊗ₜ[ℤ,scalar] sourceProductVector 1 1) = classOf 2 ∧
    D.mul scalar eligible 0 ((1 : S) ⊗ₜ[ℤ,scalar] sourceProductVector 1 1) ≠ 0 := by
  constructor
  · exact mul_classOf 1 1
  · rw [mul_classOf]
    exact classOf_ne_zero 2

example : D.comul scalar eligible 0 (classOf 1) =
    (1 : S) ⊗ₜ[ℤ,scalar] sourceProductVector 1 1 ∧
    D.comul scalar eligible 0 (classOf 1) ≠ 0 :=
  ⟨comul_classOf 1, comul_classOf_ne_zero 1⟩

example : D.leftConvolution scalar eligible 0 = D.unitCounit scalar eligible 0 ∧
    D.rightConvolution scalar eligible 0 = D.unitCounit scalar eligible 0 :=
  ⟨D.leftConvolution_eq_unitCounit scalar eligible 0,
    D.rightConvolution_eq_unitCounit scalar eligible 0⟩

example : D.unitCounit scalar eligible 0 ≫ D.unitCounit scalar eligible 0 =
    D.unitCounit scalar eligible 0 :=
  D.unitCounit_idempotent scalar eligible 0

example : ScalarBaseChange.scalarEndomorphismRingHom scalar chainHopf.X
    termsFlat chain_homology_flat 0
      (2 • (1 : Module.End ℤ (homologyHopf.X 0))) = 0 := by
  rw [ScalarBaseChange.scalarEndomorphismRingHom_smul_one]
  norm_num [scalar]

example : (2 • (1 : Module.End ℤ (homologyHopf.X 0))) ≠ 0 := by
  intro h
  have q := congrArg
    (fun g : Module.End ℤ (homologyHopf.X 0) => homologyCoordinate 1
      (g (IntegralCyclicGroupTests.classOf 1))) h
  norm_num [homologyCoordinate_classOf] at q

example : homologyMap (FlatCoefficient.complexMap coefficientReduction chainHopf.X) 0 ≫
    (flatCoefficientHomologyIso chainHopf.X termsFlat chain_homology_flat
      (ModuleCat.of ℤ (ZMod 2)) 0).hom =
    (flatCoefficientHomologyIso chainHopf.X termsFlat chain_homology_flat
      (ModuleCat.of ℤ (ZMod 4)) 0).hom ≫
    ((ModuleCat.tensorBifunctorAt ℤ).map coefficientReduction).app (chainHopf.X.homology 0) :=
  FlatCoefficient.homologyIso_coefficient_naturality
    chainHopf.X termsFlat chain_homology_flat coefficientReduction 0

example : homologyMap
    (((ModuleCat.originalCoefficientTensorFunctor ℤ (ModuleCat.of ℤ (ZMod 4))).
      mapHomologicalComplex (.down ℕ)).map (HopfObj.antipode (X := chainHopf.X)) ≫
      FlatCoefficient.complexMap coefficientReduction chainHopf.X) 0 ≫
    (flatCoefficientHomologyIso chainHopf.X termsFlat chain_homology_flat
      (ModuleCat.of ℤ (ZMod 2)) 0).hom =
    (flatCoefficientHomologyIso chainHopf.X termsFlat chain_homology_flat
      (ModuleCat.of ℤ (ZMod 4)) 0).hom ≫
    (ModuleCat.originalCoefficientTensorFunctor ℤ (ModuleCat.of ℤ (ZMod 4))).map
      (homologyMap (HopfObj.antipode (X := chainHopf.X)) 0) ≫
    ((ModuleCat.tensorBifunctorAt ℤ).map coefficientReduction).app (chainHopf.X.homology 0) :=
  FlatCoefficient.homologyIso_bivariant_naturality termsFlat chain_homology_flat
    termsFlat chain_homology_flat coefficientReduction (HopfObj.antipode (X := chainHopf.X)) 0

example : homologyMap (ScalarBaseChange.restrictedExtensionComplexIso scalar chainHopf.X).hom 0 ≫
    (ScalarBaseChange.restrictionHomologyIso scalar
      ((ScalarBaseChange.extension scalar).obj chainHopf.X) 0).hom ≫
    (ModuleCat.restrictScalars scalar).map
      (ScalarBaseChange.scalarExtensionHomologyIso scalar chainHopf.X
        termsFlat chain_homology_flat 0).hom =
    (flatCoefficientHomologyIso chainHopf.X termsFlat chain_homology_flat
      (ModuleCat.ScalarBaseChange.coefficient scalar) 0).hom ≫
    (ModuleCat.ScalarBaseChange.restrictedExtensionIso scalar).hom.app (chainHopf.X.homology 0) :=
  ScalarBaseChange.scalar_coefficient_homology_comparison
    scalar chainHopf.X termsFlat chain_homology_flat 0

example : cyclesMap (ScalarBaseChange.restrictedExtensionComplexIso scalar chainHopf.X).hom 0 ≫
    (ScalarBaseChange.restrictionCyclesIso scalar
      ((ScalarBaseChange.extension scalar).obj chainHopf.X) 0).hom ≫
    (ModuleCat.restrictScalars scalar).map
      (ScalarBaseChange.scalarExtensionCyclesIso scalar chainHopf.X
        termsFlat chain_homology_flat 0).hom =
    (flatCoefficientCyclesIso chainHopf.X termsFlat chain_homology_flat
      (ModuleCat.ScalarBaseChange.coefficient scalar) 0).hom ≫
    (ModuleCat.ScalarBaseChange.restrictedExtensionIso scalar).hom.app (chainHopf.X.cycles 0) :=
  ScalarBaseChange.scalar_coefficient_cycles_comparison
    scalar chainHopf.X termsFlat chain_homology_flat 0

end HomologicalComplex.HomologyBialgebra.NonflatScalarHomologyTests
