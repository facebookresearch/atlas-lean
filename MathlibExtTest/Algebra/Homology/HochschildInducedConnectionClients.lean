/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.HochschildInducedGauge
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Actual balanced tensor and dual polynomial coefficient connections

The matrix connection ∇(x,y)=(∂x+Xy,∂y) has actual curvature
(−2Xy,0) relative to its selected bracket connection. Tensoring
with the regular A-connection and applying the native right unit
detects (−2X²,0). Dual curvature on the first projection detects
2X. These opposite signs are actual coefficient calculations.

The client also exercises the earned balancing equation, evaluation
cancellation, nonidentity gauge, double-dual map and native raw/
normalized coefficient Lie naturality. No Connes B is assigned.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HochschildInducedConnection

open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Cartan
open ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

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

private def potential : M →ₗ[A] M where
  toFun m := (X * m.2, 0)
  map_add' m n := by ext <;> simp [mul_add]
  map_smul' a m := by ext <;> simp [smul_eq_mul] <;> ring

private def cD : CoefficientConnection ℤ A M d :=
  CoefficientConnection.addEnd ℤ A M d (diagonal d) potential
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
    simp only [euler, smul_apply, smul_eq_mul, d, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

private def firstProjection : M →ₗ[A] A := LinearMap.fst A A A
private def secondProjection : M →ₗ[A] A := LinearMap.snd A A A
private def inclusion : A →ₗ[A] M := LinearMap.inl A A A
private def tensorProjection : M ⊗[A] A →ₗ[A] A :=
  firstProjection.comp (TensorProduct.rid A M).toLinearMap

private def tensorD := tensorConnection ℤ A d cD (regularConnection ℤ A d)
private def tensorE := tensorConnection ℤ A euler cEuler (regularConnection ℤ A euler)
private def tensorBracket := tensorConnection ℤ A ⁅d, euler⁆ chosenBracket (regularConnection ℤ A ⁅d, euler⁆)

private theorem tensor_curvature_detected :
    TensorProduct.rid A M (CoefficientConnection.curvature ℤ A (M ⊗[A] A) d euler
      tensorD tensorE tensorBracket ((0, 1) ⊗ₜ[A] X)) = (-2 * X ^ 2, 0) := by
  have h := tensorConnection_curvature_tmul ℤ A d euler cD (regularConnection ℤ A d)
    cEuler (regularConnection ℤ A euler) chosenBracket (regularConnection ℤ A ⁅d, euler⁆) (0, 1) X
  rw [regularConnection_curvature, LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero] at h
  have hr := congrArg (TensorProduct.rid A M) h
  rw [curvature_formula, TensorProduct.rid_tmul] at hr
  simpa only [smul_eq_mul, mul_one] using hr.trans (by ext <;> simp [smul_eq_mul] <;> ring)

private theorem dual_curvature_detected :
    CoefficientConnection.curvature ℤ A (M →ₗ[A] A) d euler
      (dualConnection ℤ A d cD) (dualConnection ℤ A euler cEuler)
      (dualConnection ℤ A ⁅d, euler⁆ chosenBracket) firstProjection (0, 1) = 2 * X := by
  rw [dualConnection_curvature_apply, curvature_formula]
  simp [firstProjection]

-- The balance and tensor unit equations concern the actual descended map.
example : tensorPair ℤ A d cD (regularConnection ℤ A d) (X • (0, 1)) X =
    tensorPair ℤ A d cD (regularConnection ℤ A d) (0, 1) (X • X) :=
  tensorPair_balanced ℤ A d cD (regularConnection ℤ A d) X (0, 1) X

example : tensorD.map ((0, 1) ⊗ₜ[A] X) = cD.map (0, 1) ⊗ₜ[A] X + (0, 1) ⊗ₜ[A] d X :=
  tensorConnection_tmul ℤ A d cD (regularConnection ℤ A d) (0, 1) X

example : TensorProduct.rid A M (tensorD.map ((0, 1) ⊗ₜ[A] X)) = (X ^ 2, 1) := by
  rw [tensorConnection_rid]
  simpa [cD, CoefficientConnection.addEnd, diagonal, potential, d, Polynomial.derivative_mul, pow_two]

example : TensorProduct.rid A M (CoefficientConnection.curvature ℤ A (M ⊗[A] A) d euler
    tensorD tensorE tensorBracket ((0, 1) ⊗ₜ[A] X)) = (-2 * X ^ 2, 0) :=
  tensor_curvature_detected

example : CoefficientConnection.curvature ℤ A (M ⊗[A] A) d euler
    tensorD tensorE tensorBracket ((0, 1) ⊗ₜ[A] X) ≠ 0 := by
  intro h
  have he := congrArg (fun t => (TensorProduct.rid A M t).1.eval 1) h
  rw [tensor_curvature_detected] at he
  norm_num at he

-- The dual sign is the opposite actual coefficient-curvature sign.
example : CoefficientConnection.curvature ℤ A (M →ₗ[A] A) d euler
    (dualConnection ℤ A d cD) (dualConnection ℤ A euler cEuler)
    (dualConnection ℤ A ⁅d, euler⁆ chosenBracket) firstProjection (0, 1) = 2 * X :=
  dual_curvature_detected

example : CoefficientConnection.curvature ℤ A (M →ₗ[A] A) d euler
    (dualConnection ℤ A d cD) (dualConnection ℤ A euler cEuler)
    (dualConnection ℤ A ⁅d, euler⁆ chosenBracket) firstProjection (0, 1) ≠ 0 := by
  rw [dual_curvature_detected]
  intro h
  have he := congrArg (fun p : A => p.eval 1) h
  norm_num at he

-- Both terms of the evaluation connection equation are nonzero and cancel.
example : (dualConnection ℤ A d cD).map firstProjection (0, 1) = -X := by
  rw [dualConnection_apply]
  simp [firstProjection, cD, CoefficientConnection.addEnd, diagonal, potential, d]

example : firstProjection (cD.map (0, 1)) = X := by
  simp [firstProjection, cD, CoefficientConnection.addEnd, diagonal, potential, d]

example : (dualConnection ℤ A d cD).map firstProjection (0, 1) + firstProjection (cD.map (0, 1)) = 0 := by
  simpa [firstProjection, d] using
    dual_evaluation ℤ A d cD firstProjection (0, 1)

example : evaluationMap A ((tensorConnection ℤ A d
    (homConnection ℤ A d cD (regularConnection ℤ A d)) cD).map (firstProjection ⊗ₜ[A] (0, 1))) = 0 := by
  rw [evaluationMap_connection, evaluationMap_tmul]
  simp [firstProjection, d]

example : (dualConnection ℤ A d (dualConnection ℤ A d cD)).map
    (doubleDualMap A (0, 1)) firstProjection = X := by
  rw [doubleDualMap_connection, doubleDualMap_apply]
  simp [firstProjection, cD, CoefficientConnection.addEnd, diagonal, potential, d]

example : curryEquiv A
    ((homConnection ℤ A d tensorD (regularConnection ℤ A d)).map tensorProjection)
      (0, 1) X = -X ^ 2 := by
  rw [curryEquiv_apply, homConnection_apply]
  change d (firstProjection (TensorProduct.rid A M ((0, 1) ⊗ₜ[A] X))) -
    firstProjection (TensorProduct.rid A M (tensorD.map ((0, 1) ⊗ₜ[A] X))) = -X ^ 2
  rw [tensorConnection_rid, TensorProduct.rid_tmul]
  simp [firstProjection, cD, CoefficientConnection.addEnd, diagonal, potential, d, pow_two]

example : CoefficientConnection.curvature ℤ A (M × A) d euler
    (productConnection ℤ A d cD (regularConnection ℤ A d))
    (productConnection ℤ A euler cEuler (regularConnection ℤ A euler))
    (productConnection ℤ A ⁅d, euler⁆ chosenBracket (regularConnection ℤ A ⁅d, euler⁆)) ((0, 1), X) =
      ((-2 * X, 0), 0) := by
  rw [productConnection_curvature, regularConnection_curvature]
  change (curvature (0, 1), 0) = ((-2 * X, 0), 0)
  rw [curvature_formula]
  simp

-- A genuine nonidentity polynomial gauge gives the native Hom/tensor transformations.
private def gauge : M ≃ₗ[A] M where
  toFun m := (m.1 + X * m.2, m.2)
  invFun m := (m.1 - X * m.2, m.2)
  left_inv m := by ext <;> simp
  right_inv m := by ext <;> simp
  map_add' m n := by ext <;> simp [mul_add] <;> ring
  map_smul' a m := by ext <;> simp [smul_eq_mul] <;> ring

example : gauge (0, 1) = (X, 1) := by simp [gauge]

example : gauge ≠ LinearEquiv.refl A M := by
  intro h
  have he := congrArg (fun m : M => m.1.eval 1) (DFunLike.congr_fun h (0, 1))
  norm_num [gauge] at he

example : LinearEquiv.arrowCongr gauge (LinearEquiv.refl A A) firstProjection (0, 1) = -X := by
  simp [LinearEquiv.arrowCongr_apply, firstProjection, gauge]

example : CoefficientConnection.Gauge.transport ℤ A (TensorProduct.congr gauge (LinearEquiv.refl A A)) d tensorD =
    tensorConnection ℤ A d (CoefficientConnection.Gauge.transport ℤ A gauge d cD)
      (regularConnection ℤ A d) := by
  rw [tensorConnection_gauge, CoefficientConnection.Gauge.transport_refl]

example : CoefficientConnection.Gauge.transport ℤ A (LinearEquiv.arrowCongr gauge (LinearEquiv.refl A A)) d
    (dualConnection ℤ A d cD) = dualConnection ℤ A d (CoefficientConnection.Gauge.transport ℤ A gauge d cD) :=
  dualConnection_gauge ℤ A gauge d cD

-- Native coefficient intertwiners preserve the induced connections and their actual Lie maps.
private theorem second_intertwines (m : M) : secondProjection (cD.map m) = d (secondProjection m) := by
  simp [secondProjection, cD, CoefficientConnection.addEnd, diagonal, potential]

private theorem inclusion_intertwines (a : A) : inclusion (d a) = cD.map (inclusion a) := by
  simp [inclusion, cD, CoefficientConnection.addEnd, diagonal, potential, d]

example : TensorProduct.map secondProjection (LinearMap.id : A →ₗ[A] A) (tensorD.map ((0, 1) ⊗ₜ[A] X)) =
    (tensorConnection ℤ A d (regularConnection ℤ A d) (regularConnection ℤ A d)).map
      (TensorProduct.map secondProjection (LinearMap.id : A →ₗ[A] A) ((0, 1) ⊗ₜ[A] X)) :=
  tensorConnection_map ℤ A d cD (regularConnection ℤ A d) (regularConnection ℤ A d)
    (regularConnection ℤ A d) secondProjection LinearMap.id second_intertwines (fun _ => rfl) _

example : homMap A inclusion (LinearMap.id : A →ₗ[A] A)
    ((homConnection ℤ A d cD (regularConnection ℤ A d)).map firstProjection) =
      (homConnection ℤ A d (regularConnection ℤ A d) (regularConnection ℤ A d)).map
        (homMap A inclusion (LinearMap.id : A →ₗ[A] A) firstProjection) :=
  homConnection_homMap ℤ A d cD (regularConnection ℤ A d) (regularConnection ℤ A d)
    (regularConnection ℤ A d) inclusion LinearMap.id inclusion_intertwines (fun _ => rfl) firstProjection

example : CoefficientLie.normalizedChainMap ℤ A (M ⊗[A] A) d tensorD ≫
    Symmetric.normalizedCoefficientMap (AlgHom.id ℤ A)
      ((TensorProduct.map secondProjection (LinearMap.id : A →ₗ[A] A)).restrictScalars ℤ)
      (fun a x => (TensorProduct.map secondProjection (LinearMap.id : A →ₗ[A] A)).map_smul a x) =
    Symmetric.normalizedCoefficientMap (AlgHom.id ℤ A)
      ((TensorProduct.map secondProjection (LinearMap.id : A →ₗ[A] A)).restrictScalars ℤ)
      (fun a x => (TensorProduct.map secondProjection (LinearMap.id : A →ₗ[A] A)).map_smul a x) ≫
        CoefficientLie.normalizedChainMap ℤ A (A ⊗[A] A) d
          (tensorConnection ℤ A d (regularConnection ℤ A d) (regularConnection ℤ A d)) :=
  tensorNormalizedLieChainMap_naturality d cD (regularConnection ℤ A d) (regularConnection ℤ A d)
    (regularConnection ℤ A d) secondProjection LinearMap.id second_intertwines (fun _ => rfl)

example : CoefficientLie.homologyMap ℤ A (M →ₗ[A] A) d
    (homConnection ℤ A d cD (regularConnection ℤ A d)) 1 ≫
      HomologicalComplex.homologyMap (Symmetric.coefficientChainMap (AlgHom.id ℤ A)
        ((homMap A inclusion (LinearMap.id : A →ₗ[A] A)).restrictScalars ℤ)
        (fun a t => (homMap A inclusion (LinearMap.id : A →ₗ[A] A)).map_smul a t)) 1 =
    HomologicalComplex.homologyMap (Symmetric.coefficientChainMap (AlgHom.id ℤ A)
        ((homMap A inclusion (LinearMap.id : A →ₗ[A] A)).restrictScalars ℤ)
        (fun a t => (homMap A inclusion (LinearMap.id : A →ₗ[A] A)).map_smul a t)) 1 ≫
      CoefficientLie.homologyMap ℤ A (A →ₗ[A] A) d
        (homConnection ℤ A d (regularConnection ℤ A d) (regularConnection ℤ A d)) 1 :=
  homLieHomology_naturality d cD (regularConnection ℤ A d) (regularConnection ℤ A d)
    (regularConnection ℤ A d) inclusion LinearMap.id inclusion_intertwines (fun _ => rfl) 1

end MathlibExtTest.Algebra.Homology.HochschildInducedConnection
