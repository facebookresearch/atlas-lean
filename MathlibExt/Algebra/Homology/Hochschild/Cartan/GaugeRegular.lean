/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.GaugeHomology
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Regular coefficient potentials and actual unit gauge formulas

A D-connection on the regular A-module is D plus multiplication by
its value at 1. Transport by the native unit multiplication
equivalence changes that potential by −u⁻¹D(u). The formula is
earned from module Leibniz and D(u·u⁻¹)=0. The unit logarithmic
derivative satisfies the native derivation-bracket cocycle equation.
No cyclic operator on a general coefficient module is asserted.
-/

@[expose] public noncomputable section

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- The actual coefficient potential of a connection on the regular A-module. -/
def potential (D : Derivation k A A) (c : CoefficientConnection k A A D) : A := c.map 1

/-- Module Leibniz determines the whole regular connection from its value at 1. -/
theorem regular_map (D : Derivation k A A) (c : CoefficientConnection k A A D) (a : A) :
    c.map a = D a + a * potential k A D c := by
  simpa only [smul_eq_mul, mul_one, potential] using c.leibniz a 1

/-- The actual regular connection with a specified coefficient potential. -/
def ofPotential (D : Derivation k A A) (p : A) : CoefficientConnection k A A D :=
  CoefficientConnection.addEnd k A A D (regularConnection k A D) (LinearMap.lsmul A A p)

@[simp]
theorem ofPotential_map (D : Derivation k A A) (p a : A) :
    (ofPotential k A D p).map a = D a + p * a := rfl

/-- The constructed potential is exactly the specified coefficient element. -/
@[simp]
theorem potential_ofPotential (D : Derivation k A A) (p : A) :
    potential k A D (ofPotential k A D p) = p := by
  simp only [potential, ofPotential_map, D.map_one_eq_zero, mul_one, zero_add]

/-- Every regular connection is the actual connection reconstructed from its potential. -/
theorem ofPotential_potential (D : Derivation k A A) (c : CoefficientConnection k A A D) :
    ofPotential k A D (potential k A D c) = c := by
  apply ext_map k A
  ext a
  rw [ofPotential_map, regular_map]
  ring

/-- Regular connections along a fixed D are classified by their actual coefficient potential. -/
def potentialEquiv (D : Derivation k A A) : CoefficientConnection k A A D ≃ A where
  toFun := potential k A D
  invFun := ofPotential k A D
  left_inv := ofPotential_potential k A D
  right_inv := potential_ofPotential k A D

/-- The actual unit logarithmic derivative uses the inverse in Aˣ, without an inverse operation on A. -/
def unitLogDerivative (D : Derivation k A A) (q : Aˣ) : A := (↑q⁻¹ : A) * D (q : A)

/-- The unit inverse product has the actual differentiated cancellation equation. -/
theorem unit_inverse_product (D : Derivation k A A) (q : Aˣ) :
    (q : A) * D (↑q⁻¹ : A) = -(↑q⁻¹ : A) * D (q : A) := by
  have hunit : (q : A) * (↑q⁻¹ : A) = 1 := q.val_inv
  have h := D.leibniz (q : A) (↑q⁻¹ : A)
  rw [hunit, D.map_one_eq_zero] at h
  simp only [smul_eq_mul] at h
  have hs : (q : A) * D (↑q⁻¹ : A) + (↑q⁻¹ : A) * D (q : A) = 0 := h.symm
  calc
    _ = ((q : A) * D (↑q⁻¹ : A) + (↑q⁻¹ : A) * D (q : A)) -
        (↑q⁻¹ : A) * D (q : A) := by abel
    _ = _ := by rw [hs, zero_sub]; ring

/-- Differentiating a unit inverse is earned from the actual unit product and Leibniz rule. -/
theorem derivative_unit_inverse (D : Derivation k A A) (q : Aˣ) :
    D (↑q⁻¹ : A) = -((↑q⁻¹ : A) * (↑q⁻¹ : A) * D (q : A)) := by
  have hi : (↑q⁻¹ : A) * (q : A) = 1 := q.inv_val
  have h := congrArg (fun a : A => (↑q⁻¹ : A) * a) (unit_inverse_product k A D q)
  rw [← mul_assoc, hi, one_mul] at h
  simpa only [mul_neg, neg_mul, mul_assoc] using h

/-- The actual unit logarithmic derivative is additive in the algebra derivation. -/
theorem unitLogDerivative_add (D E : Derivation k A A) (q : Aˣ) :
    unitLogDerivative k A (D + E) q = unitLogDerivative k A D q + unitLogDerivative k A E q := by
  simp only [unitLogDerivative, add_apply, mul_add]

/-- Ground scalars act on the actual unit logarithmic derivative. -/
theorem unitLogDerivative_smul (r : k) (D : Derivation k A A) (q : Aˣ) :
    unitLogDerivative k A (r • D) q = r • unitLogDerivative k A D q := by
  change (↑q⁻¹ : A) • (r • D (q : A)) = r • ((↑q⁻¹ : A) • D (q : A))
  exact smul_comm _ _ _

/-- The unit logarithmic derivative has its earned Lie-bracket cocycle equation. -/
theorem unitLogDerivative_bracket (D E : Derivation k A A) (q : Aˣ) :
    D (unitLogDerivative k A E q) - E (unitLogDerivative k A D q) =
      unitLogDerivative k A ⁅D, E⁆ q := by
  change D ((↑q⁻¹ : A) * E (q : A)) - E ((↑q⁻¹ : A) * D (q : A)) =
    (↑q⁻¹ : A) * (D (E (q : A)) - E (D (q : A)))
  rw [D.leibniz, E.leibniz]
  simp only [smul_eq_mul]
  rw [derivative_unit_inverse, derivative_unit_inverse]
  ring

/-- The actual unit logarithmic derivative sends a product of units to the sum of their derivatives. -/
theorem unitLogDerivative_mul (D : Derivation k A A) (p q : Aˣ) :
    unitLogDerivative k A D (p * q) =
      unitLogDerivative k A D p + unitLogDerivative k A D q := by
  change ((↑q⁻¹ : A) * (↑p⁻¹ : A)) * D ((p : A) * (q : A)) =
    (↑p⁻¹ : A) * D (p : A) + (↑q⁻¹ : A) * D (q : A)
  rw [D.leibniz]
  simp only [smul_eq_mul]
  calc
    _ = ((↑p⁻¹ : A) * (p : A)) * ((↑q⁻¹ : A) * D (q : A)) +
        ((↑q⁻¹ : A) * (q : A)) * ((↑p⁻¹ : A) * D (p : A)) := by ring
    _ = _ := by rw [p.inv_val, q.inv_val]; ring

/-- The unit inverse has the actual negative logarithmic derivative. -/
theorem unitLogDerivative_inv (D : Derivation k A A) (q : Aˣ) :
    unitLogDerivative k A D q⁻¹ = -unitLogDerivative k A D q := by
  change (q : A) * D (↑q⁻¹ : A) = -((↑q⁻¹ : A) * D (q : A))
  simpa only [neg_mul] using unit_inverse_product k A D q

/-- The actual identity unit has zero logarithmic derivative. -/
theorem unitLogDerivative_one (D : Derivation k A A) :
    unitLogDerivative k A D (1 : Aˣ) = 0 := by
  change (1 : A) * D 1 = 0
  rw [D.map_one_eq_zero, mul_zero]

/-- The native unit multiplication equivalence transports a regular connection by the earned potential shift. -/
theorem unit_transport_potential (D : Derivation k A A) (c : CoefficientConnection k A A D)
    (q : Aˣ) :
    potential k A D (transport k A (LinearEquiv.smulOfUnit (R := A) (M := A) q) D c) =
      potential k A D c - unitLogDerivative k A D q := by
  rw [potential, transport_map_apply]
  change (q : A) * c.map ((↑q⁻¹ : A) * 1) =
    potential k A D c - (↑q⁻¹ : A) * D (q : A)
  rw [mul_one, regular_map, mul_add, ← mul_assoc]
  have hunit : (q : A) * (↑q⁻¹ : A) = 1 := q.val_inv
  rw [hunit, one_mul, unit_inverse_product]
  ring

/-- The full transported regular connection is reconstructed from the actual shifted potential. -/
theorem unit_transport_ofPotential (D : Derivation k A A) (p : A) (q : Aˣ) :
    transport k A (LinearEquiv.smulOfUnit (R := A) (M := A) q) D (ofPotential k A D p) =
      ofPotential k A D (p - unitLogDerivative k A D q) := by
  rw [← ofPotential_potential k A D
    (transport k A (LinearEquiv.smulOfUnit (R := A) (M := A) q) D (ofPotential k A D p))]
  rw [unit_transport_potential, potential_ofPotential]

/-- The actual scalar curvature of three selected regular coefficient connections. -/
def curvaturePotential (D E : Derivation k A A) (c : CoefficientConnection k A A D)
    (e : CoefficientConnection k A A E) (r : CoefficientConnection k A A ⁅D, E⁆) : A :=
  D (potential k A E e) - E (potential k A D c) - potential k A ⁅D, E⁆ r

/-- The regular coefficient curvature is multiplication by its earned scalar curvature. -/
theorem regular_curvature_apply (D E : Derivation k A A)
    (c : CoefficientConnection k A A D) (e : CoefficientConnection k A A E)
    (r : CoefficientConnection k A A ⁅D, E⁆) (a : A) :
    CoefficientConnection.curvature k A A D E c e r a =
      a * curvaturePotential k A D E c e r := by
  have h1 : CoefficientConnection.curvature k A A D E c e r 1 =
      curvaturePotential k A D E c e r := by
    change c.map (potential k A E e) - e.map (potential k A D c) - potential k A ⁅D, E⁆ r = _
    rw [regular_map, regular_map]
    dsimp only [curvaturePotential]
    ring
  have ha := (CoefficientConnection.curvature k A A D E c e r).map_smul a (1 : A)
  simpa only [smul_eq_mul, mul_one, h1] using ha

/-- The actual scalar curvature is invariant when all selected regular connections are transported by a unit. -/
theorem unit_curvaturePotential_invariant (D E : Derivation k A A)
    (c : CoefficientConnection k A A D) (e : CoefficientConnection k A A E)
    (r : CoefficientConnection k A A ⁅D, E⁆) (q : Aˣ) :
    curvaturePotential k A D E
        (transport k A (LinearEquiv.smulOfUnit (R := A) (M := A) q) D c)
        (transport k A (LinearEquiv.smulOfUnit (R := A) (M := A) q) E e)
        (transport k A (LinearEquiv.smulOfUnit (R := A) (M := A) q) ⁅D, E⁆ r) =
      curvaturePotential k A D E c e r := by
  have h := DFunLike.congr_fun (curvature_conjugation k A
    (LinearEquiv.smulOfUnit (R := A) (M := A) q) D E c e r) 1
  change CoefficientConnection.curvature k A A D E
      (transport k A (LinearEquiv.smulOfUnit (R := A) (M := A) q) D c)
      (transport k A (LinearEquiv.smulOfUnit (R := A) (M := A) q) E e)
      (transport k A (LinearEquiv.smulOfUnit (R := A) (M := A) q) ⁅D, E⁆ r) 1 =
    (q : A) * CoefficientConnection.curvature k A A D E c e r ((↑q⁻¹ : A) * 1) at h
  rw [mul_one, regular_curvature_apply, regular_curvature_apply] at h
  have hunit : (q : A) * (↑q⁻¹ : A) = 1 := q.val_inv
  simpa only [one_mul, ← mul_assoc, hunit] using h

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Gauge
