/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.HochschildInducedGauge
public import Mathlib.LinearAlgebra.Contraction

/-!
# Actual finite-projective tensor–Hom coefficient connection duality

The native rank-one map Dual(M)⊗N→Hom(M,N) intertwines the
constructed dual/tensor and Hom connections by module Leibniz.
Finite projectivity of M earns the native tensor–Hom equivalence;
the same coordinate equation earns its connection transport.
No tensor–Hom isomorphism or flatness is an input field.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- The native rank-one map intertwines the actual dual/tensor and Hom coefficient connections. -/
theorem dualTensorHom_connection (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (x : Module.Dual A M ⊗[A] N) :
    dualTensorHom A M N
        ((Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN).map x) =
      (Induced.homConnection k A D cM cN).map (dualTensorHom A M N x) := by
  refine TensorProduct.inductionOn x (fun f n => ?_) (fun x y hx hy => ?_)
  · apply LinearMap.ext
    intro m
    simp only [Induced.tensorConnection_tmul, map_add, LinearMap.add_apply,
      dualTensorHom_apply, Induced.homConnection_apply, Induced.dualConnection_apply]
    rw [cN.leibniz, sub_smul]
    abel
  · rw [map_add, map_add, map_add, map_add, hx, hy]

variable [Module.Finite A M] [Module.Projective A M]

/-- Finite projectivity earns the native tensor–Hom equivalence with the actual connection equation. -/
theorem dualTensorHomEquiv_connection (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (x : Module.Dual A M ⊗[A] N) :
    dualTensorHomEquiv A M N
        ((Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN).map x) =
      (Induced.homConnection k A D cM cN).map (dualTensorHomEquiv A M N x) := by
  exact dualTensorHom_connection k A D cM cN x

/-- The native finite-projective equivalence transports the actual tensor coefficient connection to Hom. -/
theorem dualTensorHomEquiv_transport (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) :
    Gauge.transport k A (dualTensorHomEquiv A M N) D
        (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN) =
      Induced.homConnection k A D cM cN :=
  Induced.transport_unique k A (dualTensorHomEquiv A M N) D _ _
    (dualTensorHomEquiv_connection k A D cM cN)

/-- The actual inverse tensor–Hom equivalence retains the earned inverse connection equation. -/
theorem dualTensorHomEquiv_symm_connection (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (f : M →ₗ[A] N) :
    (dualTensorHomEquiv A M N).symm ((Induced.homConnection k A D cM cN).map f) =
      (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN).map
        ((dualTensorHomEquiv A M N).symm f) := by
  apply (dualTensorHomEquiv A M N).injective
  rw [LinearEquiv.apply_symm_apply, dualTensorHomEquiv_connection, LinearEquiv.apply_symm_apply]

/-- Finite-projective tensor–Hom duality retains the actual curvature conjugation for every selected component connection. -/
theorem dualTensorHomEquiv_curvature (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆) :
    CoefficientConnection.curvature k A (M →ₗ[A] N) D E
        (Induced.homConnection k A D cM cN) (Induced.homConnection k A E eM eN)
        (Induced.homConnection k A ⁅D, E⁆ rM rN) =
      (dualTensorHomEquiv A M N).conj
        (CoefficientConnection.curvature k A (Module.Dual A M ⊗[A] N) D E
          (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) cN)
          (Induced.tensorConnection k A E (Induced.dualConnection k A E eM) eN)
          (Induced.tensorConnection k A ⁅D, E⁆ (Induced.dualConnection k A ⁅D, E⁆ rM) rN)) := by
  rw [← dualTensorHomEquiv_transport, ← dualTensorHomEquiv_transport,
    ← dualTensorHomEquiv_transport, Gauge.curvature_conjugation]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
