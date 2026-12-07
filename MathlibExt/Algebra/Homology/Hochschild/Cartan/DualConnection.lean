/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.InducedConnectionGauge

/-!
# Actual dual coefficient connections and the negative curvature action

The dual connection is the induced Hom connection to the regular
A-module with its native derivation connection. Evaluation has
the original Leibniz equation. Regular curvature is zero, so dual
curvature is the actual negative precomposition by coefficient
curvature. Native Hom gauges retain the contravariant dual map.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- The actual dual coefficient connection uses the original Hom construction and regular derivation connection. -/
def dualConnection (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    CoefficientConnection k A (M →ₗ[A] A) D := homConnection k A D c (regularConnection k A D)

@[simp]
theorem dualConnection_apply (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (f : M →ₗ[A] A) (m : M) :
    (dualConnection k A D c).map f m = D (f m) - f (c.map m) := rfl

/-- The actual dual evaluation retains its native coefficient Leibniz equation. -/
theorem dual_evaluation (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (f : M →ₗ[A] A) (m : M) :
    (dualConnection k A D c).map f m + f (c.map m) = D (f m) := by
  rw [dualConnection_apply, sub_add_cancel]

/-- The regular coefficient connection has zero actual curvature for its actual bracket connection. -/
theorem regularConnection_curvature (D E : Derivation k A A) :
    CoefficientConnection.curvature k A A D E (regularConnection k A D)
      (regularConnection k A E) (regularConnection k A ⁅D, E⁆) = 0 := by
  ext a
  change D (E a) - E (D a) - ⁅D, E⁆ a = 0
  rw [Derivation.commutator_apply]
  abel

/-- The actual dual curvature has the minus sign on precomposition by source coefficient curvature. -/
theorem dualConnection_curvature_apply (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) (f : M →ₗ[A] A) (m : M) :
    CoefficientConnection.curvature k A (M →ₗ[A] A) D E
        (dualConnection k A D c) (dualConnection k A E e) (dualConnection k A ⁅D, E⁆ r) f m =
      -f (CoefficientConnection.curvature k A M D E c e r m) := by
  rw [dualConnection, dualConnection, dualConnection, homConnection_curvature,
    regularConnection_curvature]
  change (0 : A →ₗ[A] A) (f m) - f (CoefficientConnection.curvature k A M D E c e r m) = _
  rw [LinearMap.zero_apply, zero_sub]

/-- The actual native dual gauge transports the dual connection contravariantly in the coefficient module. -/
theorem dualConnection_gauge (g : M ≃ₗ[A] N) (D : Derivation k A A)
    (c : CoefficientConnection k A M D) :
    Gauge.transport k A (LinearEquiv.arrowCongr g (LinearEquiv.refl A A)) D (dualConnection k A D c) =
      dualConnection k A D (Gauge.transport k A g D c) := by
  simpa only [dualConnection, Gauge.transport_refl] using
    homConnection_gauge k A g (LinearEquiv.refl A A) D c (regularConnection k A D)

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
