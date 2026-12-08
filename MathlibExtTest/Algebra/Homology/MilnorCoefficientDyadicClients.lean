/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientNaturality
import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveLimits
import MathlibExtTest.Algebra.Homology.SequentialHolimDoublingIntegers
import MathlibExtTest.LinearAlgebra.TensorProduct.FiniteProjectiveProductInverseTests
import Mathlib.Algebra.Homology.SingleHomology

/-!
# A nonzero dyadic lim¹ class under actual coefficient change

The inverse tower is the actual doubling integer tower. Its alternating
cokernel class is nonzero. Native homology of the degree-zero tower
identifies the preceding homology tower with the original integer tower.
The finite-projective ℤ² coefficient comparison carries this real lim¹
class to a nonzero class, and the nonidentity shear changes its two tensor
coordinates through the actual coefficient transformation square.
No epimorphism of the doubling difference or vanishing of lim¹ is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open scoped TensorProduct

namespace MathlibExtTest.MilnorCoefficientDyadicClients

abbrev U := FiniteProjectiveProductInverse.Ucat
abbrev Φ := (ModuleCat.tensorBifunctorAt ℤ).obj U
abbrev F := Φ.mapHomologicalComplex (.up ℤ)
abbrev A := SequentialHolimDoublingIntegers.cochainTower
abbrev HA := sequentialHomologyTower A 0

/-- Native homology of the actual degree-zero complexes identifies
this homology tower with the original doubling integers. -/
def homologyTowerIso : HA ≅ SequentialHolimDoublingIntegers.integerTower :=
  Functor.associator SequentialHolimDoublingIntegers.integerTower
    (single (ModuleCat ℤ) (.up ℤ) 0) (homologyFunctor (ModuleCat ℤ) (.up ℤ) 0) ≪≫
      Functor.isoWhiskerLeft SequentialHolimDoublingIntegers.integerTower
        (HomologicalComplex.homologyFunctorSingleIso
          (C := ModuleCat ℤ) (c := .up ℤ) (j := 0)) ≪≫
        Functor.rightUnitor SequentialHolimDoublingIntegers.integerTower

/-- The original alternating difference-cokernel class in the actual
preceding homology tower coordinates. -/
def originalClass : sequentialLimOne HA :=
  ((sequentialLimOneFunctor (C := ModuleCat ℤ)).mapIso homologyTowerIso).inv
    SequentialHolimDoublingIntegers.alternatingCokernelClass

theorem originalClass_readback :
    ((sequentialLimOneFunctor (C := ModuleCat ℤ)).mapIso homologyTowerIso).hom originalClass =
      SequentialHolimDoublingIntegers.alternatingCokernelClass := by
  simp [originalClass]

theorem originalClass_nonzero : originalClass ≠ 0 := by
  intro h
  have hh := congrArg
    (fun x => ((sequentialLimOneFunctor (C := ModuleCat ℤ)).mapIso homologyTowerIso).hom x) h
  rw [originalClass_readback] at hh
  exact SequentialHolimDoublingIntegers.alternatingCokernelClass_ne_zero
    (by simpa only [map_zero] using hh)

/-- This reader is the actual first finite coefficient coordinate,
independent of the new lim¹ comparison. -/
def read : U ⊗[ℤ] sequentialLimOne HA →ₗ[ℤ] sequentialLimOne HA :=
  TensorProduct.FiniteProjective.read FiniteProjectiveProductInverse.coordinates
    (fun _ : Unit => sequentialLimOne HA) 0 ()

theorem read_zero_coordinate (x : sequentialLimOne HA) :
    read (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] x) = x := by
  simp [read, TensorProduct.FiniteProjective.read_tmul,
    FiniteProjectiveProductInverse.coordinates, FiniteProjectiveProductInverse.e0,
    Module.FiniteDualBasis.coefficient]

/-- The finite-projective coefficient map on the actual nonzero
preceding homology lim¹ class. -/
def tensorClass : sequentialLimOne (sequentialHomologyTower (A ⋙ F) 0) :=
  (HomologicalComplex.SequentialMilnorCoefficients.leftIso Φ A 1).hom
    (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] originalClass)

theorem tensorClass_nonzero : tensorClass ≠ 0 := by
  intro h
  have hi : Function.Injective
      (HomologicalComplex.SequentialMilnorCoefficients.leftIso Φ A 1).hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have h0 : FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] originalClass = 0 :=
    hi (by simpa only [tensorClass, map_zero] using h)
  have hh := congrArg read h0
  rw [read_zero_coordinate, map_zero] at hh
  exact originalClass_nonzero hh

abbrev shear := ModuleCat.ofHom FiniteProjectiveProductInverse.shear
abbrev τ := (ModuleCat.tensorBifunctorAt ℤ).map shear

def secondClass : sequentialLimOne (sequentialHomologyTower (A ⋙ F) 0) :=
  (HomologicalComplex.SequentialMilnorCoefficients.leftIso Φ A 1).hom
    (FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ] originalClass)

/-- The actual shear changes the second coefficient into the sum of both
coordinates on the original nonzero lim¹ class. -/
theorem changed_class :
    sequentialLimOneMap (sequentialHomologyTowerMap
      (Functor.whiskerLeft A (τ.mapHomologicalComplex (.up ℤ))) 0) secondClass =
      (HomologicalComplex.SequentialMilnorCoefficients.leftIso Φ A 1).hom
        ((FiniteProjectiveProductInverse.e0 + FiniteProjectiveProductInverse.e1) ⊗ₜ[ℤ]
          originalClass) := by
  have he : FiniteProjectiveProductInverse.shear FiniteProjectiveProductInverse.e1 =
      FiniteProjectiveProductInverse.e0 + FiniteProjectiveProductInverse.e1 := by
    ext j; fin_cases j <;> simp [FiniteProjectiveProductInverse.shear,
      FiniteProjectiveProductInverse.e0, FiniteProjectiveProductInverse.e1]
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.SequentialMilnorCoefficients.leftMap_coefficient_naturality
      Φ Φ τ A 1) (FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ] originalClass)
  simpa only [HomologicalComplex.SequentialMilnorCoefficients.leftIso_hom,
    secondClass, ModuleCat.comp_apply, ModuleCat.tensorBifunctorAt,
    ModuleCat.tensorHomAt, TensorProduct.map_tmul, LinearMap.id_apply, he] using h.symm

example : originalClass ≠ 0 := originalClass_nonzero
example : tensorClass ≠ 0 := tensorClass_nonzero
example : read (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] originalClass) = originalClass :=
  read_zero_coordinate originalClass

example : sequentialLimOneMap (sequentialHomologyTowerMap
    (Functor.whiskerLeft A (τ.mapHomologicalComplex (.up ℤ))) 0) secondClass =
    (HomologicalComplex.SequentialMilnorCoefficients.leftIso Φ A 1).hom
      ((FiniteProjectiveProductInverse.e0 + FiniteProjectiveProductInverse.e1) ⊗ₜ[ℤ]
        originalClass) := changed_class

end MathlibExtTest.MilnorCoefficientDyadicClients
