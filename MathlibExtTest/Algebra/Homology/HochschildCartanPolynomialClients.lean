/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.NormalizedLie
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CyclicAction
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientConnection
public import MathlibExt.Algebra.Homology.Hochschild.Cartan.SecondHomotopy
public import Mathlib.Algebra.Polynomial.Derivative
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-!
# Polynomial derivations detect the connective Cartan maps

The ground is Z[X] with the actual formal derivative and the Euler
derivation X·∂_X. The first Cartan identity is evaluated on X², and
the degree-one identity is evaluated on X ⊗ X. Its raw unit-tail
correction is retained and then killed by the native normalization.
The resulting normalized Lie image is detected by the existing
derivation functional and is not a Hochschild boundary.

Translation X ↦ X+1 is an actual nonidentity algebra map intertwining
the formal derivative, and exercises operator naturality.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HochschildCartanPolynomial

open ModuleCat.Algebra.Hochschild.Cartan
open ModuleCat.Algebra.Hochschild

private abbrev A := Polynomial ℤ
private def d : Derivation ℤ A A where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change Polynomial.derivative (p * q) =
      p * Polynomial.derivative q + q * Polynomial.derivative p
    rw [Polynomial.derivative_mul]
    ring

private def euler : Derivation ℤ A A := Polynomial.X • d

private def translation : A →ₐ[ℤ] A := Polynomial.aeval (Polynomial.X + 1)

private theorem translation_derivative (p : A) : translation (d p) = d (translation p) := by
  change (Polynomial.derivative p).comp (Polynomial.X + 1) =
    Polynomial.derivative (p.comp (Polynomial.X + 1))
  rw [Polynomial.derivative_comp]
  simp

private def qOne (a b : A) : (Symmetric.normalizedChainComplex ℤ A A).X 1 :=
  (normalization ℤ A 1).hom (wordOne ℤ A a b)

private theorem qOne_detected :
    Symmetric.normalizedDegreeOneDerivation ℤ A A d (qOne 1 Polynomial.X) = 1 := by
  rw [qOne, normalization_word]
  simpa [d] using
    Symmetric.normalizedDegreeOneDerivation_tprod ℤ A A d 1 (fun _ : Fin 1 => Polynomial.X)

-- The derivation and its bracket are nonzero actual polynomial operators.
example : d Polynomial.X = 1 := by simp [d]

example : d (Polynomial.X ^ 2) = 2 * Polynomial.X := by
  simp [d, Polynomial.derivative_pow]
  ring

example : ⁅d, euler⁆ Polynomial.X = 1 := by
  simp [Derivation.commutator_apply, euler, d, Derivation.smul_apply]

-- The raw canonical B carries a nonzero polynomial word and its unit-tail term.
example : (NonUnital.connesBoundary ℤ A 0).hom (wordZero ℤ A Polynomial.X) =
    wordOne ℤ A 1 Polynomial.X + wordOne ℤ A Polynomial.X 1 :=
  boundaryB_zero_word ℤ A Polynomial.X

example : (contraction ℤ A d 0).hom (wordOne ℤ A 1 Polynomial.X) = wordZero ℤ A 1 := by
  simp [d]

example : (contraction ℤ A d 0).hom
    ((NonUnital.connesBoundary ℤ A 0).hom (wordZero ℤ A (Polynomial.X ^ 2))) =
      wordZero ℤ A (2 * Polynomial.X) := by
  have h := ConcreteCategory.congr_hom (cartan_zero ℤ A d) (wordZero ℤ A (Polynomial.X ^ 2))
  simpa [d, Polynomial.derivative_pow] using h

-- The degree-one Cartan sum has a genuine raw defect.
example : (cartanOne ℤ A d).hom (wordOne ℤ A Polynomial.X Polynomial.X) =
    (lieDerivative ℤ A d 1).hom (wordOne ℤ A Polynomial.X Polynomial.X) +
      wordOne ℤ A Polynomial.X 1 := by
  simpa [d] using cartan_one_raw_word ℤ A d Polynomial.X Polynomial.X

example : (normalization ℤ A 1).hom
    ((cartanOne ℤ A d).hom (wordOne ℤ A Polynomial.X Polynomial.X)) =
      (normalization ℤ A 1).hom
        ((lieDerivative ℤ A d 1).hom (wordOne ℤ A Polynomial.X Polynomial.X)) :=
  ConcreteCategory.congr_hom (cartan_one_normalized ℤ A d) _

example : (normalization ℤ A 1).hom
    ((lieDerivative ℤ A d 1).hom (wordOne ℤ A Polynomial.X Polynomial.X)) =
      qOne 1 Polynomial.X := by
  rw [lieDerivative_one_tprod, map_add]
  simp only [d, Polynomial.derivative_X, normalization_one_unit, add_zero, qOne]

example : Symmetric.normalizedDegreeOneDerivation ℤ A A d (qOne 1 Polynomial.X) = 1 :=
  qOne_detected

example : qOne 1 Polynomial.X ∉ LinearMap.range (Symmetric.algebraNormalizedBoundary ℤ A A 1) :=
  Symmetric.normalizedDegreeOneDerivation_not_boundary ℤ A A d _ (by rw [qOne_detected]; exact one_ne_zero)

-- The upward homotopy/B and contraction/b equations are actual canonical-map identities.
example : NonUnital.connesBoundary ℤ A 0 ≫ homotopyOne ℤ A d ≫ normalization ℤ A 2 = 0 :=
  homotopyOne_B_zero_normalized ℤ A d

example : (NonUnital.connesBoundary ℤ A 1 ≫ homotopyTwo ℤ A d +
    homotopyOne ℤ A d ≫ NonUnital.connesBoundary ℤ A 2) ≫ normalization ℤ A 3 = 0 :=
  homotopy_B_one_normalized ℤ A d

example : (NonUnital.bComplex ℤ A).d 2 1 ≫ contraction ℤ A d 0 = 0 :=
  contraction_boundary_two ℤ A d

example : contraction ℤ A euler 0 ≫ lieDerivative ℤ A d 0 -
    lieDerivative ℤ A d 1 ≫ contraction ℤ A euler 0 =
      contraction ℤ A ⁅d, euler⁆ 0 :=
  lieDerivative_contraction_commutator ℤ A d euler 0

-- The coefficient connection is the actual derivative, and earns its contraction commutator.
example : (regularConnection ℤ A d).map (Polynomial.X ^ 2) = 2 * Polynomial.X := by
  simp [regularConnection, d, Polynomial.derivative_pow]
  ring

example : (regularConnection ℤ A d).map.comp (Symmetric.degreeOneDerivation ℤ A A euler) -
    (Symmetric.degreeOneDerivation ℤ A A euler).comp
      (coefficientLie ℤ A A d (regularConnection ℤ A d) 1).hom =
        Symmetric.degreeOneDerivation ℤ A A ⁅d, euler⁆ :=
  coefficientLie_contraction_commutator ℤ A A d euler (regularConnection ℤ A d)

example : (coefficientNormalizedLie ℤ A A d (regularConnection ℤ A d) 1).hom =
    (normalizedLieDerivative ℤ A d 1).hom :=
  coefficientNormalizedLie_regular ℤ A d 1

-- The normalized operator is the actual descent, not a supplied homology comparison.
example : normalization ℤ A 1 ≫ normalizedLieDerivative ℤ A d 1 =
    lieDerivative ℤ A d 1 ≫ normalization ℤ A 1 :=
  normalization_lieDerivative ℤ A d 1

example : lieChainMap ℤ A d ≫ (CyclicConnes.regularMixed ℤ A).connesOrdinaryInclusion =
    (CyclicConnes.regularMixed ℤ A).connesOrdinaryInclusion ≫ lieConnesMap ℤ A d :=
  lieConnesMap_inclusion ℤ A d

-- The algebra map is nonidentity and compatible with the actual derivation.
example : translation Polynomial.X = Polynomial.X + 1 := by simp [translation]

example : translation ≠ AlgHom.id ℤ A := by
  intro h
  have hx := DFunLike.congr_fun h Polynomial.X
  have hc := congrArg (fun p : A => p.coeff 0) hx
  simpa [translation] using hc

example : (TensorPower.consLevelMap translation.toLinearMap 1).comp
    (contraction ℤ A d 1).hom =
      (contraction ℤ A d 1).hom.comp (TensorPower.consLevelMap translation.toLinearMap 2) :=
  contraction_naturality ℤ translation d d translation_derivative 1

example : (MixedComplex.connesTotalFunctor (C := ModuleCat ℤ)).map
    (CyclicConnes.regularAlgebraMap ℤ translation) ≫ lieConnesMap ℤ A d =
      lieConnesMap ℤ A d ≫
        (MixedComplex.connesTotalFunctor (C := ModuleCat ℤ)).map
          (CyclicConnes.regularAlgebraMap ℤ translation) :=
  lieConnesMap_naturality ℤ translation d d translation_derivative

end MathlibExtTest.Algebra.Homology.HochschildCartanPolynomial
