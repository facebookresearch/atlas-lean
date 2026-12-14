/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplexKernelBaseChange
public import MathlibExtTest.Algebra.Homology.PolynomialSquareZeroKernelCoefficientTests

/-!
# Scalar extension of the same polynomial kernel classes

The coefficient ring is the original nonflat square-zero extension `S`.
The original polynomial kernel classes are mapped by native extension of
scalars and its actual kernel comparison. Their reader uses the native
extension/restriction adjunction and the original coefficient evaluation.
Its values follow from the adjunction unit square, without a kernel Iso,
flatness premise, or a supplied reader equation.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex
open CochainComplex.HomComplex.Cochain
open MathlibExtTest.PolynomialSquareZeroKernelCoefficients

attribute [local instance] CochainComplex.HomComplex.Cochain.extendScalars_additive

namespace MathlibExtTest.PolynomialSquareZeroKernelBaseChange

abbrev σ : ℤ →+* S := algebraMap ℤ S
abbrev F : M ⥤ ModuleCat.{0} S := ModuleCat.extendScalars σ
abbrev G := F.mapHomologicalComplex (.up ℤ)
abbrev Rf : ModuleCat.{0} S ⥤ M := ModuleCat.restrictScalars σ
abbrev adj := ModuleCat.extendRestrictScalarsAdj σ
abbrev coefficientModule : ModuleCat.{0} S := ModuleCat.of S S
abbrev εF := G.map εP

def originalUnitElement : U.X 0 :=
  (singleObjXSelf (ComplexShape.up ℤ) 0 Z).inv.hom 1

def coefficientInput : A.X 0 ⟶ Rf.obj coefficientModule := ModuleCat.ofHom
  { toFun := fun x => coefficient ((singleObjXSelf (ComplexShape.up ℤ) 0 P).hom.hom x)
    map_add' := fun x y => by simp
    map_smul' := fun r x => by
      change coefficient ((singleObjXSelf (ComplexShape.up ℤ) 0 P).hom.hom (r • x)) =
        σ r * coefficient ((singleObjXSelf (ComplexShape.up ℤ) 0 P).hom.hom x)
      rw [LinearMap.map_smul, coefficient.toLinearMap.map_smul]
      exact Algebra.smul_def r _ }

def coefficientEvaluation : F.obj (A.X 0) ⟶ coefficientModule :=
  (adj.homEquiv _ _).symm coefficientInput

theorem coefficientEvaluation_unit :
    adj.unit.app (A.X 0) ≫ Rf.map coefficientEvaluation = coefficientInput := by
  change (adj.homEquiv (A.X 0) coefficientModule) coefficientEvaluation = coefficientInput
  exact (adj.homEquiv _ _).apply_symm_apply coefficientInput

def baseChangedClass (p : Polynomial ℤ) (hp : polynomialAugmentation p = 0) :
    HomComplex.Cochain (G.obj U) (kernel εF) 0 :=
  ((originalClass p hp).map F).comp
    (ofHom (kernelComparison εP G)) (add_zero 0)

theorem baseChangedClass_inclusion (p : Polynomial ℤ)
    (hp : polynomialAugmentation p = 0) :
    (baseChangedClass p hp).comp (ofHom (kernel.ι εF)) (add_zero 0) =
      (ofHom (polynomialPoint p)).map F := by
  simpa only [baseChangedClass, originalClass, liftKernel_comp_ι] using
    map_comp_kernelComparison_ι F εP (originalClass p hp)

def baseChangeReader (z : HomComplex.Cochain (G.obj U) (kernel εF) 0) : S :=
  coefficientEvaluation.hom
    (((z.comp (ofHom (kernel.ι εF)) (add_zero 0)).v 0 0 rfl).hom
      ((adj.unit.app (U.X 0)).hom originalUnitElement))

theorem baseChangeReader_original (p : Polynomial ℤ)
    (hp : polynomialAugmentation p = 0) :
    baseChangeReader (baseChangedClass p hp) = coefficient p := by
  let f := (polynomialPoint p).f 0
  have hUnit : adj.unit.app (U.X 0) ≫ Rf.map (F.map f) ≫
        Rf.map coefficientEvaluation = f ≫ coefficientInput := by
    calc
      _ = f ≫ adj.unit.app (A.X 0) ≫ Rf.map coefficientEvaluation := by
        simpa only [Category.assoc, Functor.id_map, Functor.comp_map] using
          congrArg (fun g => g ≫ Rf.map coefficientEvaluation) (adj.unit.naturality f).symm
      _ = _ := by rw [coefficientEvaluation_unit]
  have hValue := ConcreteCategory.congr_hom hUnit originalUnitElement
  change coefficientEvaluation.hom
      ((F.map f).hom ((adj.unit.app (U.X 0)).hom originalUnitElement)) =
    coefficient ((singleObjXSelf (ComplexShape.up ℤ) 0 P).hom.hom
      (f.hom originalUnitElement)) at hValue
  have hPoint : (singleObjXSelf (ComplexShape.up ℤ) 0 P).hom.hom
      (f.hom originalUnitElement) = p := by
    simpa only [f, polynomialPoint, originalUnitElement, ambientReader, ofHom_v] using
      (ambientReader_point (V := P) p)
  unfold baseChangeReader
  rw [baseChangedClass_inclusion, map_v, ofHom_v]
  exact hValue.trans (congrArg coefficient hPoint)

example : ¬ Module.Flat ℤ S := target_not_flat

example : (baseChangeReader (baseChangedClass (Polynomial.X + Polynomial.X ^ 2)
    (by simp [polynomialAugmentation]))).snd = 1 := by
  simpa [coefficient_X_add_square, nilpotent, TrivSqZeroExt.inr] using
    congrArg TrivSqZeroExt.snd (baseChangeReader_original
      (Polynomial.X + Polynomial.X ^ 2) (by simp [polynomialAugmentation]))

example : (baseChangeReader (baseChangedClass (2 * Polynomial.X)
    (by simp [polynomialAugmentation]))).snd = 2 := by
  simpa [coefficient, nilpotent, TrivSqZeroExt.inr] using
    congrArg TrivSqZeroExt.snd (baseChangeReader_original
      (2 * Polynomial.X) (by simp [polynomialAugmentation]))

example : baseChangeReader (baseChangedClass (Polynomial.X ^ 2)
    (by simp [polynomialAugmentation])) = 0 := by
  rw [baseChangeReader_original, coefficient_X_square]

end MathlibExtTest.PolynomialSquareZeroKernelBaseChange
