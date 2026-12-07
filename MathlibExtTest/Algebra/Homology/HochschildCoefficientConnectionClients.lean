/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientLieUniverses
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Basic

/-!
# Nonzero coefficient connections, curvature and naturality

On Z[X]², the connection ∇(x,y)=(∂x+Xy,∂y) and the diagonal
Euler connection have actual curvature (x,y)↦(−2Xy,0) relative
to the selected ∂-connection. Its normalized degree-one image
is detected by the canonical derivation reader and is not a boundary.

A nonidentity coefficient shear and translation X↦X+1 exercise
the earned chain-map naturality. The torsion coefficient Z/3 has
a genuine zero Euler connection, while a ∂-connection is impossible.
Its Cartan commutator with ∂ has a detected value −1.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HochschildCoefficientConnection

open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Cartan

private abbrev A := Polynomial ℤ
private abbrev X : A := Polynomial.X
private abbrev M := A × A

private def d : Derivation ℤ A A where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change Polynomial.derivative (p * q) = p * Polynomial.derivative q + q * Polynomial.derivative p
    rw [Polynomial.derivative_mul]
    ring

private def euler : Derivation ℤ A A := X • d

private def diagonal (D : Derivation ℤ A A) : CoefficientConnection ℤ A M D where
  map :=
    { toFun m := (D m.1, D m.2)
      map_add' m n := by ext <;> simp [map_add]
      map_smul' r m := by ext <;> simp [map_smul] }
  leibniz a m := by
    apply Prod.ext
    · change D (a * m.1) = D a * m.1 + a * D m.1
      rw [D.leibniz]
      simp only [smul_eq_mul]
      ring
    · change D (a * m.2) = D a * m.2 + a * D m.2
      rw [D.leibniz]
      simp only [smul_eq_mul]
      ring

private def potential (p : A) : M →ₗ[A] M where
  toFun m := (p * m.2, 0)
  map_add' m n := by ext <;> simp [mul_add]
  map_smul' a m := by ext <;> simp [smul_eq_mul] <;> ring

private def cD : CoefficientConnection ℤ A M d :=
  CoefficientConnection.addEnd ℤ A M d (diagonal d) (potential X)

private def cEuler : CoefficientConnection ℤ A M euler := diagonal euler

private theorem derivation_bracket : ⁅d, euler⁆ = d := by
  ext p
  change d (X * d p) - X * d (d p) = d p
  rw [d.leibniz]
  simp only [smul_eq_mul]
  have hX : d X = 1 := by simp [d]
  rw [hX]
  ring

private def chosenBracket : CoefficientConnection ℤ A M ⁅d, euler⁆ where
  map := cD.map
  leibniz a m := by rw [derivation_bracket]; exact cD.leibniz a m

private def curvature : M →ₗ[A] M :=
  CoefficientConnection.curvature ℤ A M d euler cD cEuler chosenBracket

private theorem curvature_formula (m : M) : curvature m = (-2 * X * m.2, 0) := by
  apply Prod.ext
  · change d (euler m.1) + X * euler m.2 - euler (d m.1 + X * m.2) -
        (d m.1 + X * m.2) = -2 * X * m.2
    simp only [euler, smul_apply, smul_eq_mul, d, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_X]
    ring
  · change d (euler m.2) - euler (d m.2) - d m.2 = 0
    simp only [euler, smul_apply, smul_eq_mul, d, Polynomial.derivative_mul,
      Polynomial.derivative_X]
    ring

private def qOne (m : M) : (Symmetric.normalizedChainComplex ℤ A M).X 1 :=
  (Coefficients.normalization ℤ A M 1).hom
    (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X))

private theorem update_one (a b : A) :
    Function.update (fun _ : Fin 1 => a) 0 b = (fun _ : Fin 1 => b) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp

private theorem qOne_reader (m : M) : Symmetric.normalizedDegreeOneDerivation ℤ A M d (qOne m) = m := by
  rw [qOne, Coefficients.normalization_tprod, Symmetric.normalizedDegreeOneDerivation_tprod]
  simp [d]

private def normalizedCurvatureImage : (Symmetric.normalizedChainComplex ℤ A M).X 1 :=
  ((CoefficientLie.normalizedEndChainMap ℤ A M curvature).f 1).hom (qOne (0, 1))

private theorem normalizedCurvatureImage_value : normalizedCurvatureImage = qOne (-2 * X, 0) := by
  have h := ConcreteCategory.congr_hom (congrArg (fun f => f.f 1)
    (CoefficientLie.normalization_endChainMap ℤ A M curvature))
      ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X))
  change normalizedCurvatureImage = (Coefficients.normalization ℤ A M 1).hom
    (((CoefficientLie.endChainMap ℤ A M curvature).f 1).hom
      ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X))) at h
  rw [CoefficientLie.endChainMap_f] at h
  change normalizedCurvatureImage = qOne (curvature (0, 1)) at h
  rw [curvature_formula] at h
  simpa only [mul_one] using h

-- The connection and its curvature have actual nonzero coefficient values.
example : cD.map (0, 1) = (X, 0) := by
  simp [cD, CoefficientConnection.addEnd, diagonal, potential, d]

example : (CoefficientConnection.bracket ℤ A M d euler cD cEuler).map (0, 1) = (-X, 0) := by
  simp [CoefficientConnection.bracket, cD, cEuler, CoefficientConnection.addEnd,
    diagonal, potential, d, euler]

example : curvature (0, 1) = (-2 * X, 0) := by rw [curvature_formula]; simp

example : curvature ≠ 0 := by
  intro h
  have hm := DFunLike.congr_fun h (0, 1)
  have hp := congrArg (fun m : M => m.1.eval 1) hm
  norm_num [curvature_formula] at hp

example (a : A) (m : M) : curvature (a • m) = a • curvature m := curvature.map_smul a m

-- The raw matrix Lie action retains its unit-tail term and normalization kills that term.
example : (coefficientLie ℤ A M d cD 1).hom
    ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X)) =
      (X, 0) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X) +
        (0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => (1 : A)) := by
  rw [coefficientLie_tprod]
  simp [cD, CoefficientConnection.addEnd, diagonal, potential, d, Fin.sum_univ_one, update_one]

example : (coefficientNormalizedLie ℤ A M d cD 1).hom (qOne (0, 1)) = qOne (X, 0) := by
  have h := ConcreteCategory.congr_hom (CoefficientLie.normalization ℤ A M d cD 1)
    ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X))
  have hz := Coefficients.normalization_unit ℤ A M 1 (0, 1)
    (fun _ : Fin 1 => (1 : A)) 0 rfl
  have hraw : (coefficientLie ℤ A M d cD 1).hom
      ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X)) =
        (X, 0) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X) +
          (0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => (1 : A)) := by
    rw [coefficientLie_tprod]
    simp [cD, CoefficientConnection.addEnd, diagonal, potential, d, Fin.sum_univ_one, update_one]
  rw [hraw, map_add, hz, add_zero] at h
  exact h

example : Symmetric.normalizedDegreeOneDerivation ℤ A M d (qOne (X, 0)) = (X, 0) :=
  qOne_reader _

example : qOne (X, 0) ∉ LinearMap.range (Symmetric.algebraNormalizedBoundary ℤ A M 1) :=
  Symmetric.normalizedDegreeOneDerivation_not_boundary ℤ A M d _ (by
    rw [qOne_reader]
    intro h
    have hp := congrArg (fun m : M => m.1.eval 1) h
    norm_num at hp)

example : normalizedCurvatureImage = qOne (-2 * X, 0) := normalizedCurvatureImage_value

example : Symmetric.normalizedDegreeOneDerivation ℤ A M d normalizedCurvatureImage = (-2 * X, 0) := by
  rw [normalizedCurvatureImage_value, qOne_reader]

example : normalizedCurvatureImage ∉ LinearMap.range (Symmetric.algebraNormalizedBoundary ℤ A M 1) :=
  Symmetric.normalizedDegreeOneDerivation_not_boundary ℤ A M d _ (by
    rw [normalizedCurvatureImage_value, qOne_reader]
    intro h
    have hp := congrArg (fun m : M => m.1.eval 1) h
    norm_num at hp)

-- The all-degree Cartan relation is sign-sensitive already in incoming degree two.
example : Symmetric.normalizedDegreeOneDerivation ℤ A M d
    ((Coefficients.normalization ℤ A M 1).hom
      ((coefficientLie ℤ A M d cD 1).hom
          ((Coefficients.contraction ℤ A M euler 1).hom
            ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ ![X, X])) -
        (Coefficients.contraction ℤ A M euler 1).hom
          ((coefficientLie ℤ A M d cD 2).hom
            ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ ![X, X])))) = -(0, 1) := by
  rw [CoefficientLie.contraction_commutator_apply, derivation_bracket,
    Coefficients.contraction_tprod]
  simp [d, Coefficients.normalization_tprod, Symmetric.normalizedDegreeOneDerivation_tprod,
    hochschildDropLast]

example : (CoefficientLie.chainMap ℤ A M d cD).f 3 ≫ (Symmetric.chainComplex ℤ A M).d 3 2 =
    (Symmetric.chainComplex ℤ A M).d 3 2 ≫ (CoefficientLie.chainMap ℤ A M d cD).f 2 :=
  CoefficientLie.boundary ℤ A M d cD 2

example : Coefficients.homologyContraction ℤ A M euler 1 ≫ CoefficientLie.homologyMap ℤ A M d cD 1 -
    CoefficientLie.homologyMap ℤ A M d cD 2 ≫ Coefficients.homologyContraction ℤ A M euler 1 =
      Coefficients.homologyContraction ℤ A M ⁅d, euler⁆ 1 :=
  CoefficientLie.homology_contraction_commutator ℤ A M d euler cD 1

example : CoefficientLie.chainMap ℤ A M euler cEuler ≫ CoefficientLie.chainMap ℤ A M d cD -
    CoefficientLie.chainMap ℤ A M d cD ≫ CoefficientLie.chainMap ℤ A M euler cEuler -
      CoefficientLie.chainMap ℤ A M ⁅d, euler⁆ chosenBracket = CoefficientLie.endChainMap ℤ A M curvature :=
  CoefficientLie.curvature_chainMap ℤ A M d euler cD cEuler chosenBracket

-- Translation changes the algebra and the actual connection's potential.
private def translation : A →ₐ[ℤ] A := Polynomial.aeval (X + 1)
private def translatedCoefficients : M →ₗ[ℤ] M :=
  translation.toLinearMap.prodMap translation.toLinearMap
private def translatedConnection : CoefficientConnection ℤ A M d :=
  CoefficientConnection.addEnd ℤ A M d (diagonal d) (potential (X + 1))

private theorem translation_derivative (p : A) : translation (d p) = d (translation p) := by
  change (Polynomial.derivative p).comp (X + 1) = Polynomial.derivative (p.comp (X + 1))
  rw [Polynomial.derivative_comp]
  simp

private theorem translated_action (a : A) (m : M) :
    translatedCoefficients (a • m) = translation a • translatedCoefficients m := by
  ext <;> simp [translatedCoefficients, smul_eq_mul, map_mul]

private theorem translated_connection (m : M) :
    translatedCoefficients (cD.map m) = translatedConnection.map (translatedCoefficients m) := by
  ext <;> simp [translatedCoefficients, translatedConnection, cD,
    CoefficientConnection.addEnd, diagonal, potential, map_add, map_mul, translation_derivative,
    translation]

example : translation X = X + 1 := by simp [translation]

example : translation ≠ AlgHom.id ℤ A := by
  intro h
  have hx := DFunLike.congr_fun h X
  have hp := congrArg (fun p : A => p.coeff 0) hx
  simpa [translation] using hp

example : CoefficientLie.chainMap ℤ A M d cD ≫
    Symmetric.coefficientChainMap translation translatedCoefficients translated_action =
      Symmetric.coefficientChainMap translation translatedCoefficients translated_action ≫
        CoefficientLie.chainMap ℤ A M d translatedConnection :=
  CoefficientLie.chainMap_naturality translation translatedCoefficients translated_action d d cD
    translatedConnection translation_derivative translated_connection

example : CoefficientLie.normalizedChainMap ℤ A M d cD ≫
    Symmetric.normalizedCoefficientMap translation translatedCoefficients translated_action =
      Symmetric.normalizedCoefficientMap translation translatedCoefficients translated_action ≫
        CoefficientLie.normalizedChainMap ℤ A M d translatedConnection :=
  CoefficientLie.normalizedChainMap_naturality translation translatedCoefficients translated_action d d cD
    translatedConnection translation_derivative translated_connection

example : CoefficientLie.chainMap ℤ A (ULift.{1} M) d
    (CoefficientLie.liftConnection ℤ A M d cD) ≫
      Symmetric.coefficientChainMapAt.{0, 0, 0, 0, 0, 1} translation translatedCoefficients translated_action =
    Symmetric.coefficientChainMapAt.{0, 0, 0, 0, 0, 1} translation translatedCoefficients translated_action ≫
      CoefficientLie.chainMap ℤ A (ULift.{1} M) d
        (CoefficientLie.liftConnection ℤ A M d translatedConnection) :=
  CoefficientLie.chainMap_naturalityAt.{0, 0, 0, 0, 0, 1} translation translatedCoefficients
    translated_action d d cD translatedConnection translation_derivative translated_connection

-- A nonidentity coefficient shear preserves the same actual matrix connection and curvature.
private def shear : M →ₗ[ℤ] M where
  toFun m := (m.1 + m.2, m.2)
  map_add' m n := by ext <;> simp <;> abel
  map_smul' r m := by ext <;> simp [smul_add]

private theorem shear_action (a : A) (m : M) : shear (a • m) = a • shear m := by
  ext <;> simp [shear, smul_add]

private theorem shear_connection (m : M) : shear (cD.map m) = cD.map (shear m) := by
  ext <;> simp [shear, cD, CoefficientConnection.addEnd, diagonal, potential, map_add] <;> ring

example : shear (0, 1) = (1, 1) := by simp [shear]

example : shear ≠ (LinearMap.id : M →ₗ[ℤ] M) := by
  intro h
  have hx := congrArg Prod.fst (DFunLike.congr_fun h (0, 1))
  simpa [shear] using hx

example : CoefficientLie.homologyMap ℤ A M d cD 2 ≫
    HomologicalComplex.homologyMap (Symmetric.coefficientChainMap (AlgHom.id ℤ A) shear shear_action) 2 =
      HomologicalComplex.homologyMap (Symmetric.coefficientChainMap (AlgHom.id ℤ A) shear shear_action) 2 ≫
        CoefficientLie.homologyMap ℤ A M d cD 2 :=
  CoefficientLie.homologyMap_naturality (AlgHom.id ℤ A) shear shear_action d d cD cD
    (fun _ => rfl) shear_connection 2

-- Evaluation at zero gives a nonflat coefficient module with an earned Euler connection.
private def augmentation : A →ₐ[ℤ] ZMod 3 := Polynomial.aeval 0
local instance : Algebra A (ZMod 3) := augmentation.toRingHom.toAlgebra
local instance : IsScalarTower ℤ A (ZMod 3) := IsScalarTower.of_algHom augmentation
local instance : SMulCommClass ℤ A (ZMod 3) where
  smul_comm r a m := by
    change (r : ZMod 3) * (augmentation a * m) = augmentation a * ((r : ZMod 3) * m)
    ring

private theorem euler_augmented_zero (a : A) : augmentation (euler a) = 0 := by
  change augmentation (X * d a) = 0
  rw [map_mul]
  simp [augmentation]

private def torsionEuler : CoefficientConnection ℤ A (ZMod 3) euler where
  map := 0
  leibniz a m := by
    simp only [LinearMap.zero_apply, smul_zero, add_zero]
    change 0 = augmentation (euler a) * m
    rw [euler_augmented_zero, zero_mul]

private theorem torsion_not_flat : ¬ Module.Flat ℤ (ZMod 3) := by
  intro h
  letI := h
  have hr : IsSMulRegular ℤ (3 : ℤ) := by
    intro x y hxy
    change (3 : ℤ) * x = 3 * y at hxy
    omega
  have hz : IsSMulRegular (ZMod 3) (algebraMap ℤ (ZMod 3) 3) :=
    IsSMulRegular.of_flat (S := ZMod 3) hr
  have heq : algebraMap ℤ (ZMod 3) 3 • (1 : ZMod 3) =
      algebraMap ℤ (ZMod 3) 3 • (0 : ZMod 3) := by norm_num [Algebra.smul_def]
  exact one_ne_zero (hz heq)

example : ¬ Module.Flat ℤ (ZMod 3) := torsion_not_flat

example : torsionEuler.map (1 : ZMod 3) = 0 := rfl

example : (CoefficientLie.liftConnection ℤ A (ZMod 3) euler torsionEuler).map
    (ULift.up (1 : ZMod 3) : ULift.{1} (ZMod 3)) = ULift.up 0 :=
  CoefficientLie.liftConnection_map_apply ℤ A (ZMod 3) euler torsionEuler _

example : ¬ Nonempty (CoefficientConnection ℤ A (ZMod 3) d) :=
  no_connection_of_annihilator ℤ A (M := ZMod 3) d X (by simp [d]) (fun m => by
    change augmentation X * m = 0
    simp [augmentation])

example : (coefficientLie ℤ A (ZMod 3) euler torsionEuler 1).hom
    ((1 : ZMod 3) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X)) =
      (1 : ZMod 3) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X) := by
  rw [coefficientLie_tprod]
  simp [torsionEuler, euler, d, Fin.sum_univ_one]

example : Coefficients.zeroCoefficientEquiv ℤ A (ZMod 3)
    ((coefficientLie ℤ A (ZMod 3) euler torsionEuler 0).hom
        ((Coefficients.contraction ℤ A (ZMod 3) d 0).hom
          ((1 : ZMod 3) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X))) -
      (Coefficients.contraction ℤ A (ZMod 3) d 0).hom
        ((coefficientLie ℤ A (ZMod 3) euler torsionEuler 1).hom
          ((1 : ZMod 3) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X)))) = -1 := by
  rw [CoefficientLie.contraction_commutator_apply, Coefficients.contraction_zero_tprod,
    Coefficients.zeroCoefficientEquiv_tprod]
  simp [Derivation.commutator_apply, d, euler, augmentation]

example : Coefficients.normalizedHomologyContraction ℤ A (ZMod 3) d 1 ≫
    CoefficientLie.normalizedHomologyMap ℤ A (ZMod 3) euler torsionEuler 1 -
      CoefficientLie.normalizedHomologyMap ℤ A (ZMod 3) euler torsionEuler 2 ≫
        Coefficients.normalizedHomologyContraction ℤ A (ZMod 3) d 1 =
          Coefficients.normalizedHomologyContraction ℤ A (ZMod 3) ⁅euler, d⁆ 1 :=
  CoefficientLie.normalized_homology_contraction_commutator ℤ A (ZMod 3) euler d torsionEuler 1

end MathlibExtTest.Algebra.Homology.HochschildCoefficientConnection
