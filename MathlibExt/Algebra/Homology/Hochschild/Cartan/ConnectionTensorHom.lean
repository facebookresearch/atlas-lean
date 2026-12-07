/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ConnectionEvaluation

/-!
# Native tensor–Hom currying preserves the actual induced connections

The native tensor lift equivalence is the coefficient currying map.
The tensor/Hom connection formulas make its two derivatives equal:
the target coefficient derivative occurs once, and the two source
coefficient derivatives occur with minus signs. This earns transport
of the actual connection and curvature through the native equivalence.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w w' w''

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

section Linear

variable (A : Type v) [CommRing A]
  {M : Type w} [AddCommGroup M] [Module A M]
  {N : Type w'} [AddCommGroup N] [Module A N]
  {P : Type w''} [AddCommGroup P] [Module A P]

/-- Actual coefficient currying is exactly the native tensor lift equivalence. -/
def curryEquiv : (M ⊗[A] N →ₗ[A] P) ≃ₗ[A] (M →ₗ[A] N →ₗ[A] P) :=
  (TensorProduct.lift.equiv (RingHom.id A) M N P).symm

@[simp]
theorem curryEquiv_apply (f : M ⊗[A] N →ₗ[A] P) (m : M) (n : N) :
    curryEquiv A f m n = f (m ⊗ₜ[A] n) := rfl

end Linear

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]
  {P : Type w''} [AddCommGroup P] [Module k P] [Module A P]
  [SMulCommClass k A P] [IsScalarTower k A P]

/-- Native currying intertwines the actual tensor–Hom connections. -/
theorem curryEquiv_connection (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cP : CoefficientConnection k A P D) (f : M ⊗[A] N →ₗ[A] P) :
    curryEquiv A ((homConnection k A D (tensorConnection k A D cM cN) cP).map f) =
      (homConnection k A D cM (homConnection k A D cN cP)).map (curryEquiv A f) := by
  ext m n
  change cP.map (f (m ⊗ₜ[A] n)) - f ((tensorConnection k A D cM cN).map (m ⊗ₜ[A] n)) =
    (cP.map (f (m ⊗ₜ[A] n)) - f (m ⊗ₜ[A] cN.map n)) - f (cM.map m ⊗ₜ[A] n)
  rw [tensorConnection_tmul, map_add]
  abel

/-- The actual induced coefficient connection transports through the native currying equivalence. -/
theorem curryEquiv_transport (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cP : CoefficientConnection k A P D) :
    Gauge.transport k A (curryEquiv A) D
        (homConnection k A D (tensorConnection k A D cM cN) cP) =
      homConnection k A D cM (homConnection k A D cN cP) :=
  transport_unique k A (curryEquiv A) D _ _ (curryEquiv_connection k A D cM cN cP)

/-- The native coefficient currying equivalence transports actual curvature with all selected connections retained. -/
theorem curryEquiv_curvature (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cP : CoefficientConnection k A P D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (eP : CoefficientConnection k A P E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆)
    (rP : CoefficientConnection k A P ⁅D, E⁆) :
    CoefficientConnection.curvature k A (M →ₗ[A] N →ₗ[A] P) D E
        (homConnection k A D cM (homConnection k A D cN cP))
        (homConnection k A E eM (homConnection k A E eN eP))
        (homConnection k A ⁅D, E⁆ rM (homConnection k A ⁅D, E⁆ rN rP)) =
      (curryEquiv A).conj (CoefficientConnection.curvature k A (M ⊗[A] N →ₗ[A] P) D E
        (homConnection k A D (tensorConnection k A D cM cN) cP)
        (homConnection k A E (tensorConnection k A E eM eN) eP)
        (homConnection k A ⁅D, E⁆ (tensorConnection k A ⁅D, E⁆ rM rN) rP)) := by
  rw [← curryEquiv_transport, ← curryEquiv_transport, ← curryEquiv_transport,
    Gauge.curvature_conjugation]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
