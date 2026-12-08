/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.TensorConnectionCoevaluation

/-!
# Finite-free trace, coevaluation and coefficient curvature pairing

The native trace contraction identifies the categorical dimension
with the contraction of the basis-free coevaluation. The actual
Hom connection composition law gives the trace product rule for
maps in both directions. Native tensor–Hom connection transport
and the negative dual curvature sign retain the two terms in the
trace of Hom curvature. Every trace assertion uses finite-free
modules; the preceding duality and coevaluation use finite projectivity.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

section Linear

variable (A : Type v) [CommRing A] (M : Type w) [AddCommGroup M] [Module A M]
  [Module.Free A M] [Module.Finite A M]

/-- Native finite-free dimension is the contraction of the actual basis-free coevaluation. -/
theorem contractLeft_coevaluation :
    contractLeft A M (coevaluation A M) = (Module.finrank A M : A) := by
  rw [← LinearMap.trace_eq_contract_apply, dualTensorHom_coevaluation, LinearMap.trace_id]

/-- The scalar coevaluation and evaluation composite is multiplication by the native finite-free rank. -/
theorem contractLeft_coevaluationMap (a : A) :
    contractLeft A M (coevaluationMap A M a) = a * (Module.finrank A M : A) := by
  rw [coevaluationMap_apply, map_smul, contractLeft_coevaluation]
  rfl

end Linear

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]
  [Module.Free A M] [Module.Finite A M] [Module.Free A N] [Module.Finite A N]

/-- Native trace retains the actual Hom connection product rule for two oppositely directed coefficient maps. -/
theorem trace_composition_connection (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (f : M →ₗ[A] N) (g : N →ₗ[A] M) :
    D (LinearMap.trace A M (g.comp f)) =
      LinearMap.trace A M (((Induced.homConnection k A D cN cM).map g).comp f) +
        LinearMap.trace A M (g.comp ((Induced.homConnection k A D cM cN).map f)) := by
  rw [← trace_homConnection k A D cM, Induced.composition, map_add]

/-- The actual trace product rule is compatible with native cyclicity for the two coefficient maps. -/
theorem trace_composition_connection_cyclic (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (f : M →ₗ[A] N) (g : N →ₗ[A] M) :
    D (LinearMap.trace A N (f.comp g)) =
      LinearMap.trace A N (f.comp ((Induced.homConnection k A D cN cM).map g)) +
        LinearMap.trace A N (((Induced.homConnection k A D cM cN).map f).comp g) := by
  rw [← LinearMap.trace_comp_comm' f g, trace_composition_connection,
    LinearMap.trace_comp_comm', LinearMap.trace_comp_comm']

/-- Actual Hom curvature trace retains the negative source term and the target term under native tensor–Hom duality. -/
theorem trace_hom_curvature (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆) :
    LinearMap.trace A (M →ₗ[A] N) (CoefficientConnection.curvature k A (M →ₗ[A] N) D E
        (Induced.homConnection k A D cM cN) (Induced.homConnection k A E eM eN)
        (Induced.homConnection k A ⁅D, E⁆ rM rN)) =
      -LinearMap.trace A M (CoefficientConnection.curvature k A M D E cM eM rM) *
          (Module.finrank A N : A) +
        (Module.finrank A (Module.Dual A M) : A) *
          LinearMap.trace A N (CoefficientConnection.curvature k A N D E cN eN rN) := by
  rw [dualTensorHomEquiv_curvature, LinearMap.trace_conj',
    trace_tensor_curvature, trace_dual_curvature]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
