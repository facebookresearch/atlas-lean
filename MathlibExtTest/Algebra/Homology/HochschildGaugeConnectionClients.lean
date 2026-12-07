/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeEndomorphisms
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Actual triangular polynomial gauges and their coefficient potentials

The A-linear gauge (x,y)↦(x+py,y) has inverse (x,y)↦(x−py,y).
Transporting the diagonal D-connection gives
(x,y)↦(Dx−D(p)y,Dy), with actual A-linear shift (−D(p)y,0).
For p=X, its normalized degree-one Lie image is detected as (−1,0)
and is not a boundary. The full gauge family has zero curvature
when its selected bracket connection is also transported; retaining
the old bracket connection instead gives detected curvature (−1,0).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HochschildGaugeConnection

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

private def gauge (p : A) : M ≃ₗ[A] M where
  toFun m := (m.1 + p * m.2, m.2)
  invFun m := (m.1 - p * m.2, m.2)
  left_inv m := by ext <;> simp
  right_inv m := by ext <;> simp
  map_add' m n := by ext <;> simp [mul_add] <;> ring
  map_smul' a m := by ext <;> simp [smul_eq_mul] <;> ring

private theorem gauge_formula (D : Derivation ℤ A A) (p : A) (m : M) :
    (CoefficientConnection.Gauge.transport ℤ A (gauge p) D (diagonal D)).map m =
      (D m.1 - D p * m.2, D m.2) := by
  apply Prod.ext
  · change D (m.1 - p * m.2) + p * D m.2 = D m.1 - D p * m.2
    rw [map_sub, D.leibniz]
    simp only [smul_eq_mul]
    ring
  · rfl

private theorem shift_formula (D : Derivation ℤ A A) (p : A) (m : M) :
    CoefficientConnection.Gauge.shift ℤ A (gauge p) D (diagonal D) m = (-D p * m.2, 0) := by
  change (CoefficientConnection.Gauge.transport ℤ A (gauge p) D (diagonal D)).map m - (D m.1, D m.2) = _
  rw [gauge_formula]
  ext <;> simp <;> ring

private theorem diagonal_curvature (D E : Derivation ℤ A A) :
    CoefficientConnection.curvature ℤ A M D E (diagonal D) (diagonal E) (diagonal ⁅D, E⁆) = 0 := by
  apply LinearMap.ext
  intro m
  apply Prod.ext
  · change D (E m.1) - E (D m.1) - ⁅D, E⁆ m.1 = 0
    rw [Derivation.commutator_apply]
    abel
  · change D (E m.2) - E (D m.2) - ⁅D, E⁆ m.2 = 0
    rw [Derivation.commutator_apply]
    abel

private def cD := CoefficientConnection.Gauge.transport ℤ A (gauge X) d (diagonal d)
private def cEuler := CoefficientConnection.Gauge.transport ℤ A (gauge X) euler (diagonal euler)
private def bracketConnection := CoefficientConnection.Gauge.transport ℤ A (gauge X) ⁅d, euler⁆ (diagonal ⁅d, euler⁆)

private theorem derivation_bracket : ⁅d, euler⁆ = d := by
  ext p
  change d (X * d p) - X * d (d p) = d p
  rw [d.leibniz]
  simp only [smul_eq_mul]
  have hX : d X = 1 := by simp [d]
  rw [hX]
  ring

private def qOne (m : M) : (Symmetric.normalizedChainComplex ℤ A M).X 1 :=
  (Coefficients.normalization ℤ A M 1).hom
    (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X))

private theorem update_one (a b : A) :
    Function.update (fun _ : Fin 1 => a) 0 b = (fun _ : Fin 1 => b) := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  simp

private theorem raw_lie_image : (coefficientLie ℤ A M d cD 1).hom
    ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X)) =
      (-1, 0) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X) +
        (0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => (1 : A)) := by
  rw [coefficientLie_tprod]
  simp [cD, gauge_formula, d, Fin.sum_univ_one, update_one]

private theorem normalized_lie_image :
    (coefficientNormalizedLie ℤ A M d cD 1).hom (qOne (0, 1)) = qOne (-1, 0) := by
  have h := ConcreteCategory.congr_hom (CoefficientLie.normalization ℤ A M d cD 1)
    ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X))
  have hz := Coefficients.normalization_unit ℤ A M 1 (0, 1)
    (fun _ : Fin 1 => (1 : A)) 0 rfl
  rw [raw_lie_image, map_add, hz, add_zero] at h
  exact h

private theorem qOne_reader (m : M) : Symmetric.normalizedDegreeOneDerivation ℤ A M d (qOne m) = m := by
  rw [qOne, Coefficients.normalization_tprod, Symmetric.normalizedDegreeOneDerivation_tprod]
  simp [d]

-- The gauge and its inverse are actual nonidentity polynomial coefficient maps.
example : gauge X (0, 1) = (X, 1) := by simp [gauge]

example : (gauge X).symm (0, 1) = (-X, 1) := by simp [gauge]

example (m : M) : (gauge X).symm (gauge X m) = m := (gauge X).symm_apply_apply m

example : gauge X ≠ LinearEquiv.refl A M := by
  intro h
  have hm := DFunLike.congr_fun h (0, 1)
  have he := congrArg (fun m : M => m.1.eval 1) hm
  norm_num [gauge] at he

example (p q : A) : (gauge p).trans (gauge q) = gauge (p + q) := by
  apply LinearEquiv.ext
  intro m
  apply Prod.ext
  · change m.1 + p * m.2 + q * m.2 = m.1 + (p + q) * m.2
    ring
  · rfl

-- The actual connection change has the minus sign from g∇g⁻¹.
example : cD.map (0, 1) = (-1, 0) := by simp [cD, gauge_formula, d]

example : cEuler.map (0, 1) = (-X, 0) := by simp [cEuler, gauge_formula, euler, d]

example (m : M) : CoefficientConnection.Gauge.shift ℤ A (gauge X) d (diagonal d) m = (-m.2, 0) := by
  simp [shift_formula, d]

example : CoefficientConnection.Gauge.shift ℤ A (gauge (X ^ 2)) d (diagonal d) (0, 1) = (-2 * X, 0) := by
  rw [shift_formula]
  simpa [d, Polynomial.derivative_X_sq, Polynomial.C_eq_natCast]

example : CoefficientConnection.Gauge.endDerivative ℤ A d (diagonal d) (gauge X).toLinearMap (0, 1) = (1, 0) := by
  change (d ((0 : A) + X * 1), d (1 : A)) - (d (0 : A) + X * d (1 : A), d (1 : A)) = (1, 0)
  simp [d]

example : cD = CoefficientConnection.addEnd ℤ A M d (diagonal d)
    (CoefficientConnection.Gauge.shift ℤ A (gauge X) d (diagonal d)) :=
  CoefficientConnection.Gauge.transport_eq_addShift ℤ A (gauge X) d (diagonal d)

example : CoefficientConnection.Gauge.shift ℤ A ((gauge X).trans (gauge (X ^ 2))) d (diagonal d) =
    CoefficientConnection.Gauge.shift ℤ A (gauge (X ^ 2)) d (diagonal d) +
      (gauge (X ^ 2)).conj (CoefficientConnection.Gauge.shift ℤ A (gauge X) d (diagonal d)) :=
  CoefficientConnection.Gauge.shift_trans ℤ A (gauge X) (gauge (X ^ 2)) d (diagonal d)

-- All three connection choices must be transported in the curvature equation.
example : CoefficientConnection.curvature ℤ A M d euler cD cEuler bracketConnection = 0 :=
  (CoefficientConnection.Gauge.curvature_zero_iff ℤ A (gauge X) d euler (diagonal d) (diagonal euler)
    (diagonal ⁅d, euler⁆)).2 (diagonal_curvature d euler)

example : CoefficientConnection.curvature ℤ A M d euler cD cEuler (diagonal ⁅d, euler⁆) (0, 1) = (-1, 0) := by
  change cD.map (cEuler.map (0, 1)) - cEuler.map (cD.map (0, 1)) -
    (⁅d, euler⁆ 0, ⁅d, euler⁆ 1) = (-1, 0)
  simp [cD, cEuler, gauge_formula, derivation_bracket, d, euler]

-- Native coefficient gauges retain their actual tensor coordinates and normalization.
example : ((CoefficientConnection.Gauge.chainIso ℤ A (gauge X)).hom.f 1).hom
    ((0, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X)) =
      (X, 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => X) := by
  rw [CoefficientConnection.Gauge.rawMap_f_tprod]
  simp [gauge]

example : ((CoefficientConnection.Gauge.normalizedChainIso ℤ A (gauge X)).hom.f 1).hom (qOne (0, 1)) = qOne (X, 1) := by
  rw [qOne, Coefficients.normalization_tprod, CoefficientConnection.Gauge.normalizedMap_f_tprod]
  simp [qOne, Coefficients.normalization_tprod, gauge]

example : Symmetric.normalizationProjection ℤ A M ≫ (CoefficientConnection.Gauge.normalizedChainIso ℤ A (gauge X)).hom =
    (CoefficientConnection.Gauge.chainIso ℤ A (gauge X)).hom ≫ Symmetric.normalizationProjection ℤ A M :=
  CoefficientConnection.Gauge.normalization_chainIso ℤ A (gauge X)

example : (coefficientNormalizedLie ℤ A M d cD 1).hom (qOne (0, 1)) = qOne (-1, 0) :=
  normalized_lie_image

example : Symmetric.normalizedDegreeOneDerivation ℤ A M d
    ((coefficientNormalizedLie ℤ A M d cD 1).hom (qOne (0, 1))) = (-1, 0) := by
  rw [normalized_lie_image, qOne_reader]

example : (coefficientNormalizedLie ℤ A M d cD 1).hom (qOne (0, 1)) ∉
    LinearMap.range (Symmetric.algebraNormalizedBoundary ℤ A M 1) :=
  Symmetric.normalizedDegreeOneDerivation_not_boundary ℤ A M d _ (by
    rw [normalized_lie_image, qOne_reader]
    intro h
    have he := congrArg (fun m : M => m.1.eval 0) h
    norm_num at he)

example : CoefficientLie.chainMap ℤ A M d cD = (CoefficientConnection.Gauge.chainIso ℤ A (gauge X)).inv ≫
    CoefficientLie.chainMap ℤ A M d (diagonal d) ≫ (CoefficientConnection.Gauge.chainIso ℤ A (gauge X)).hom :=
  CoefficientConnection.Gauge.chainMap_conjugation ℤ A (gauge X) d (diagonal d)

example : CoefficientLie.homologyMap ℤ A M d cD 2 = (CoefficientConnection.Gauge.homologyIso ℤ A (gauge X) 2).inv ≫
    CoefficientLie.homologyMap ℤ A M d (diagonal d) 2 ≫ (CoefficientConnection.Gauge.homologyIso ℤ A (gauge X) 2).hom :=
  CoefficientConnection.Gauge.homology_conjugation ℤ A (gauge X) d (diagonal d) 2

example : Coefficients.normalizedHomologyContraction ℤ A M euler 1 ≫
    (CoefficientConnection.Gauge.normalizedHomologyIso ℤ A (gauge X) 1).hom =
      (CoefficientConnection.Gauge.normalizedHomologyIso ℤ A (gauge X) 2).hom ≫
        Coefficients.normalizedHomologyContraction ℤ A M euler 1 :=
  CoefficientConnection.Gauge.normalized_homology_contraction_square ℤ A (gauge X) euler 1

-- The transformed projection is an actual new connection intertwiner.
private def projection : M →ₗ[A] A := LinearMap.fst A A A

private def headEnd : M →ₗ[A] M where
  toFun m := (m.1, 0)
  map_add' m n := by ext <;> simp
  map_smul' a m := by ext <;> simp

example : (CoefficientConnection.Gauge.endDerivative ℤ A d cD
      (CoefficientConnection.Gauge.endDerivative ℤ A euler cEuler headEnd) -
    CoefficientConnection.Gauge.endDerivative ℤ A euler cEuler
      (CoefficientConnection.Gauge.endDerivative ℤ A d cD headEnd) -
    CoefficientConnection.Gauge.endDerivative ℤ A ⁅d, euler⁆ (diagonal ⁅d, euler⁆) headEnd) (0, 1) =
      (1, 0) := by
  rw [CoefficientConnection.Gauge.endDerivative_curvature]
  change CoefficientConnection.curvature ℤ A M d euler cD cEuler (diagonal ⁅d, euler⁆)
      (headEnd (0, 1)) - headEnd
        (CoefficientConnection.curvature ℤ A M d euler cD cEuler (diagonal ⁅d, euler⁆) (0, 1)) = (1, 0)
  have hz : headEnd (0, 1) = (0 : M) := rfl
  rw [hz, map_zero]
  have hc : CoefficientConnection.curvature ℤ A M d euler cD cEuler
      (diagonal ⁅d, euler⁆) (0, 1) = (-1, 0) := by
    change cD.map (cEuler.map (0, 1)) - cEuler.map (cD.map (0, 1)) -
      (⁅d, euler⁆ 0, ⁅d, euler⁆ 1) = (-1, 0)
    simp [cD, cEuler, gauge_formula, derivation_bracket, d, euler]
  rw [hc]
  simp [headEnd]

example (m : M) : CoefficientConnection.Gauge.transportMap A (gauge X) (LinearEquiv.refl A A) projection m =
    m.1 - X * m.2 := rfl

example (m : M) : CoefficientConnection.Gauge.transportMap A (gauge X) (LinearEquiv.refl A A) projection (cD.map m) =
    d (CoefficientConnection.Gauge.transportMap A (gauge X) (LinearEquiv.refl A A) projection m) := by
  have h := CoefficientConnection.Gauge.transportMap_intertwines ℤ A (gauge X) (LinearEquiv.refl A A) projection
    d (diagonal d) (regularConnection ℤ A d) (fun _ => rfl) m
  simpa only [CoefficientConnection.Gauge.transport_refl] using h

-- The regular potential and unit formulas retain their actual original coefficient data.
example : CoefficientConnection.Gauge.potential ℤ A d (CoefficientConnection.Gauge.ofPotential ℤ A d (X ^ 2)) = X ^ 2 :=
  CoefficientConnection.Gauge.potential_ofPotential ℤ A d (X ^ 2)

example (q : Aˣ) : CoefficientConnection.Gauge.potential ℤ A d
    (CoefficientConnection.Gauge.transport ℤ A (LinearEquiv.smulOfUnit (R := A) (M := A) q) d
      (CoefficientConnection.Gauge.ofPotential ℤ A d X)) = X - CoefficientConnection.Gauge.unitLogDerivative ℤ A d q := by
  rw [CoefficientConnection.Gauge.unit_transport_potential, CoefficientConnection.Gauge.potential_ofPotential]

example (q : Aˣ) : d (CoefficientConnection.Gauge.unitLogDerivative ℤ A euler q) - euler (CoefficientConnection.Gauge.unitLogDerivative ℤ A d q) =
    CoefficientConnection.Gauge.unitLogDerivative ℤ A ⁅d, euler⁆ q := CoefficientConnection.Gauge.unitLogDerivative_bracket ℤ A d euler q

-- Explicit lifting retains the actual triangular gauge and connection conjugation.
example : (CoefficientConnection.Gauge.liftGauge A (gauge X) : ULift.{1} M ≃ₗ[A] ULift.{1} M) (ULift.up (0, 1)) =
    ULift.up (X, 1) := by rw [CoefficientConnection.Gauge.liftGauge_apply]; simp [gauge]

example : CoefficientLie.chainMap ℤ A (ULift.{1} M) d
    (CoefficientLie.liftConnection ℤ A M d cD) =
      (CoefficientConnection.Gauge.chainIsoAt.{0, 0, 0, 0, 1} ℤ A (gauge X)).inv ≫
        CoefficientLie.chainMap ℤ A (ULift.{1} M) d
          (CoefficientLie.liftConnection ℤ A M d (diagonal d)) ≫
            (CoefficientConnection.Gauge.chainIsoAt.{0, 0, 0, 0, 1} ℤ A (gauge X)).hom :=
  CoefficientConnection.Gauge.chainMap_conjugationAt.{0, 0, 0, 0, 1} ℤ A (gauge X) d (diagonal d)

end MathlibExtTest.Algebra.Homology.HochschildGaugeConnection
