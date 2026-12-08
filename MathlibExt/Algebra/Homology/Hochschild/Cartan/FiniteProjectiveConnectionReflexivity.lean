/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.FiniteProjectiveConnectionDuality

/-!
# Earned coefficient connection reflexivity for finite-projective modules

Native finite projectivity earns Module.IsReflexive and the actual
Module.evalEquiv. Its coefficient map is the original double-dual
evaluation map. The already constructed double-dual connection
therefore gives actual reflexivity transport and curvature covariance.
No reflexivity isomorphism is supplied as an assumption.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  [Module.Finite A M] [Module.Projective A M]

/-- The earned native reflexivity map retains the actual double-dual evaluation coordinates. -/
theorem evalEquiv_apply (m : M) (f : Module.Dual A M) : Module.evalEquiv A M m f = f m := rfl

/-- The native finite-projective evaluation equivalence intertwines actual coefficient connections. -/
theorem evalEquiv_connection (D : Derivation k A A) (c : CoefficientConnection k A M D) (m : M) :
    Module.evalEquiv A M (c.map m) =
      (Induced.dualConnection k A D (Induced.dualConnection k A D c)).map (Module.evalEquiv A M m) := by
  change Induced.doubleDualMap A (c.map m) =
    (Induced.dualConnection k A D (Induced.dualConnection k A D c)).map (Induced.doubleDualMap A m)
  exact (Induced.doubleDualMap_connection k A D c m).symm

/-- Finite projectivity earns the native actual reflexivity connection transport. -/
theorem evalEquiv_transport (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    Gauge.transport k A (Module.evalEquiv A M) D c =
      Induced.dualConnection k A D (Induced.dualConnection k A D c) :=
  Induced.transport_unique k A (Module.evalEquiv A M) D _ _ (evalEquiv_connection k A D c)

/-- The earned native reflexivity map retains the actual double-dual coefficient curvature. -/
theorem evalEquiv_curvature (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    CoefficientConnection.curvature k A (Module.Dual A (Module.Dual A M)) D E
        (Induced.dualConnection k A D (Induced.dualConnection k A D c))
        (Induced.dualConnection k A E (Induced.dualConnection k A E e))
        (Induced.dualConnection k A ⁅D, E⁆ (Induced.dualConnection k A ⁅D, E⁆ r)) =
      (Module.evalEquiv A M).conj (CoefficientConnection.curvature k A M D E c e r) := by
  rw [← evalEquiv_transport, ← evalEquiv_transport, ← evalEquiv_transport,
    Gauge.curvature_conjugation]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
