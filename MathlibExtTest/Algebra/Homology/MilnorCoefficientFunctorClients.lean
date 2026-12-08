/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.SequentialMilnorCoefficientFunctors
import MathlibExtTest.Algebra.Homology.NegativeCyclicMilnorPolynomialClients

/-!
# Actual Milnor functor maps for nonflat polynomial weights

The admitted tower is the actual finite-column tower of F₂[T] over ℤ.
The tower map is induced by T↦T²+T. Two finite-projective coefficient
functors tensor with ℤ² and ℤ. Their transformation projects the first
coefficient coordinate, and is genuinely noninjective on the polynomial
module. The whole actual Milnor functor square preserves this transformation,
rather than requiring an isomorphism of coefficient functors.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped TensorProduct
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic

namespace MathlibExtTest.MilnorCoefficientFunctorClients

abbrev P := NegativeCyclicCompletionFixture.polynomial
abbrev U := FiniteProjectiveProductInverse.Ucat
abbrev Z := ModuleCat.of ℤ ℤ
abbrev Φ := (ModuleCat.tensorBifunctorAt ℤ).obj U
abbrev Ψ := (ModuleCat.tensorBifunctorAt ℤ).obj Z
abbrev M := NegativeTensorCompletion.original

/-- The actual nonflat polynomial tower is admitted by its proved
complex-level difference epimorphism. -/
def admitted : HomologicalComplex.SequentialMilnorCoefficients.MilnorTower (ModuleCat ℤ) :=
  ⟨ColumnTower.tower M, ColumnDifference.difference_epi M⟩

/-- The tower map is the original nonidentity polynomial substitution. -/
def polynomialMap : admitted ⟶ admitted := ObjectProperty.homMk
  (ColumnTower.map M M
    (NegativeCyclicCompletionFixture.mixedMap NegativeCyclicCompletionFixture.coefficient)
    (NegativeCyclicCompletionFixture.fullMap NegativeCyclicCompletionFixture.coefficient)
    (NegativeCyclicCompletionFixture.fullMap_normalized NegativeCyclicCompletionFixture.coefficient))

def projection : U ⟶ Z := ModuleCat.ofHom (LinearMap.proj 0)
abbrev τ := (ModuleCat.tensorBifunctorAt ℤ).map projection

/-- The scalar output reader is the native tensor unitor. -/
def readScalar : Z ⊗[ℤ] P →ₗ[ℤ] P := (TensorProduct.lid ℤ P).toLinearMap

/-- The second input coefficient is detected independently of the
projection and the new Milnor functor isomorphism. -/
def readSecond : U ⊗[ℤ] P →ₗ[ℤ] P :=
  TensorProduct.FiniteProjective.read FiniteProjectiveProductInverse.coordinates
    (fun _ : Unit => P) 1 ()

theorem projection_first_value :
    readScalar ((τ.app NegativeCyclicCompletionFixture.torsion)
      (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] (Polynomial.X : P))) = Polynomial.X := by
  simp [τ, projection, readScalar, ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt,
    FiniteProjectiveProductInverse.e0]

theorem projection_second_value :
    (τ.app NegativeCyclicCompletionFixture.torsion)
      (FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ] (Polynomial.X : P)) = 0 := by
  simp [τ, projection, ModuleCat.tensorBifunctorAt, ModuleCat.tensorHomAt,
    FiniteProjectiveProductInverse.e1]

theorem second_tensor_nonzero :
    FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ] (Polynomial.X : P) ≠ 0 := by
  intro h
  have hh := congrArg (fun x => (readSecond x).coeff 1) h
  norm_num [readSecond, TensorProduct.FiniteProjective.read_tmul,
    FiniteProjectiveProductInverse.coordinates, FiniteProjectiveProductInverse.e1,
    Module.FiniteDualBasis.coefficient] at hh

theorem projection_noninjective :
    ¬ Function.Injective (τ.app NegativeCyclicCompletionFixture.torsion) := by
  intro h
  apply second_tensor_nonzero
  exact h (by simpa only [map_zero] using projection_second_value)

/-- The new functor comparison retains the original actual tower map. -/
theorem polynomial_tower_square :
    (HomologicalComplex.SequentialMilnorCoefficients.milnorFunctor (ModuleCat ℤ) 0 ⋙
      Φ.mapShortComplex).map polynomialMap ≫
        (HomologicalComplex.SequentialMilnorCoefficients.milnorCoefficientNatIso Φ 0).hom.app
          admitted =
      (HomologicalComplex.SequentialMilnorCoefficients.milnorCoefficientNatIso Φ 0).hom.app
          admitted ≫
        (HomologicalComplex.SequentialMilnorCoefficients.coefficientTowerFunctor Φ ⋙
          HomologicalComplex.SequentialMilnorCoefficients.milnorFunctor (ModuleCat ℤ) 0).map
          polynomialMap :=
  (HomologicalComplex.SequentialMilnorCoefficients.milnorCoefficientNatIso Φ 0).hom.naturality
    polynomialMap

/-- The whole Milnor square accepts the actual noninvertible coefficient
projection, with both target towers and all endpoint maps retained. -/
theorem projection_sequence_square :
    ((HomologicalComplex.SequentialMilnorCoefficients.milnorFunctor (ModuleCat ℤ) 0).obj
      admitted).mapNatTrans τ ≫
        (HomologicalComplex.SequentialMilnorCoefficients.milnorCoefficientNatIso Ψ 0).hom.app
          admitted =
      (HomologicalComplex.SequentialMilnorCoefficients.milnorCoefficientNatIso Φ 0).hom.app
          admitted ≫
        (HomologicalComplex.SequentialMilnorCoefficients.milnorFunctor (ModuleCat ℤ) 0).map
          ((HomologicalComplex.SequentialMilnorCoefficients.coefficientTowerTransformation Φ Ψ τ).app
            admitted) :=
  HomologicalComplex.SequentialMilnorCoefficients.milnorCoefficientNatIso_coefficient_square
    Φ Ψ τ 0 admitted

example : ¬ Module.Flat ℤ P := NegativeCyclicCompletionFixture.polynomial_nonflat
example : readScalar ((τ.app NegativeCyclicCompletionFixture.torsion)
    (FiniteProjectiveProductInverse.e0 ⊗ₜ[ℤ] (Polynomial.X : P))) = Polynomial.X := projection_first_value
example : (τ.app NegativeCyclicCompletionFixture.torsion)
    (FiniteProjectiveProductInverse.e1 ⊗ₜ[ℤ] (Polynomial.X : P)) = 0 := projection_second_value
example : ¬ Function.Injective (τ.app NegativeCyclicCompletionFixture.torsion) := projection_noninjective

example : NegativeCyclicCompletionFixture.coefficient ≠
    𝟙 NegativeCyclicCompletionFixture.torsion := NegativeCyclicCompletionFixture.coefficient_not_identity

end MathlibExtTest.MilnorCoefficientFunctorClients
