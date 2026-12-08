/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoevaluationNaturality
public import Mathlib.LinearAlgebra.Trace

/-!
# The native finite-free trace preserves actual coefficient connections

Native trace is scoped to its finite-free contraction formula.
The tensor–Hom connection equivalence and actual evaluation map
earn tr(∇End f)=D(tr f). Native trace gauge invariance and native
tensor/transpose identities give the actual curvature trace laws.
Curvature trace is retained; no universal zero trace is asserted.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- Native contraction preserves the actual dual/tensor coefficient connection. -/
theorem contractLeft_connection (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (x : Module.Dual A M ⊗[A] M) :
    contractLeft A M ((Induced.tensorConnection k A D (Induced.dualConnection k A D c) c).map x) =
      D (contractLeft A M x) :=
  Induced.evaluationMap_connection k A D c (regularConnection k A D) x

section FiniteFree

variable [Module.Free A M] [Module.Finite A M]

/-- The native finite-free trace has its exact native contraction formula. -/
theorem trace_contraction (f : M →ₗ[A] M) :
    LinearMap.trace A M f = contractLeft A M ((dualTensorHomEquiv A M M).symm f) :=
  DFunLike.congr_fun (LinearMap.trace_eq_contract' A M) f

/-- The native trace of the actual induced Hom connection is the original derivation of native trace. -/
theorem trace_homConnection (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (f : M →ₗ[A] M) :
    LinearMap.trace A M ((Induced.homConnection k A D c c).map f) = D (LinearMap.trace A M f) := by
  rw [trace_contraction, dualTensorHomEquiv_symm_connection, contractLeft_connection,
    ← trace_contraction]

/-- The existing actual endomorphism connection derivative satisfies the same earned native trace equation. -/
theorem trace_endDerivative (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (f : M →ₗ[A] M) :
    LinearMap.trace A M (Gauge.endDerivative k A D c f) = D (LinearMap.trace A M f) := by
  rw [← Induced.homConnection_endDerivative]
  exact trace_homConnection k A D c f

/-- The actual dual coefficient curvature is minus the native transpose of source curvature. -/
theorem dual_curvature_eq (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    CoefficientConnection.curvature k A (Module.Dual A M) D E
        (Induced.dualConnection k A D c) (Induced.dualConnection k A E e)
        (Induced.dualConnection k A ⁅D, E⁆ r) =
      -(CoefficientConnection.curvature k A M D E c e r).dualMap := by
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro m
  exact Induced.dualConnection_curvature_apply k A D E c e r f m

/-- Native finite-free trace retains the actual minus sign of dual coefficient curvature. -/
theorem trace_dual_curvature (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    LinearMap.trace A (Module.Dual A M) (CoefficientConnection.curvature k A (Module.Dual A M) D E
        (Induced.dualConnection k A D c) (Induced.dualConnection k A E e)
        (Induced.dualConnection k A ⁅D, E⁆ r)) =
      -LinearMap.trace A M (CoefficientConnection.curvature k A M D E c e r) := by
  rw [dual_curvature_eq, map_neg]
  congr 1
  exact LinearMap.trace_transpose' _

variable {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]
  [Module.Free A N] [Module.Finite A N]

/-- Native trace preserves actual curvature gauge conjugation; curvature itself need not vanish. -/
theorem trace_curvature_gauge (g : M ≃ₗ[A] N) (D E : Derivation k A A)
    (c : CoefficientConnection k A M D) (e : CoefficientConnection k A M E)
    (r : CoefficientConnection k A M ⁅D, E⁆) :
    LinearMap.trace A N (CoefficientConnection.curvature k A N D E
        (Gauge.transport k A g D c) (Gauge.transport k A g E e) (Gauge.transport k A g ⁅D, E⁆ r)) =
      LinearMap.trace A M (CoefficientConnection.curvature k A M D E c e r) := by
  rw [Gauge.curvature_conjugation, LinearMap.trace_conj']

/-- Native finite-free tensor trace retains both actual coefficient curvature contributions. -/
theorem trace_tensor_curvature (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆) :
    LinearMap.trace A (M ⊗[A] N) (CoefficientConnection.curvature k A (M ⊗[A] N) D E
        (Induced.tensorConnection k A D cM cN) (Induced.tensorConnection k A E eM eN)
        (Induced.tensorConnection k A ⁅D, E⁆ rM rN)) =
      LinearMap.trace A M (CoefficientConnection.curvature k A M D E cM eM rM) * (Module.finrank A N : A) +
        (Module.finrank A M : A) * LinearMap.trace A N (CoefficientConnection.curvature k A N D E cN eN rN) := by
  rw [Induced.tensorConnection_curvature, map_add, LinearMap.trace_tensorProduct',
    LinearMap.trace_tensorProduct', LinearMap.trace_id, LinearMap.trace_id]

end FiniteFree

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
