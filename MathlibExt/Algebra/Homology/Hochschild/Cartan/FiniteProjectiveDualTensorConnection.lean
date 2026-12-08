/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.HochschildFiniteProjectiveDuality

/-!
# Native finite-projective dual tensor connection equivalence

The native dualDistribEquiv is earned from finite projectivity
of its two source modules. The actual dual/tensor connection formula
and the original Leibniz rule show that this equivalence preserves
the induced connection. Curvature is transported through that
earned native equivalence, with each selected connection retained.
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
  [Module.Finite A M] [Module.Projective A M] [Module.Finite A N] [Module.Projective A N]

/-- The actual native dual tensor equivalence intertwines the earned dual/tensor coefficient connections. -/
theorem dualDistribEquiv_connection (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (x : Module.Dual A M ⊗[A] Module.Dual A N) :
    TensorProduct.dualDistribEquiv A M N
        ((Induced.tensorConnection k A D (Induced.dualConnection k A D cM)
          (Induced.dualConnection k A D cN)).map x) =
      (Induced.dualConnection k A D (Induced.tensorConnection k A D cM cN)).map
        (TensorProduct.dualDistribEquiv A M N x) := by
  refine TensorProduct.inductionOn x (fun f g => ?_) (fun x y hx hy => ?_)
  · apply TensorProduct.ext'
    intro m n
    simp only [Induced.tensorConnection_tmul, map_add, LinearMap.add_apply,
      Induced.dualConnection_apply, TensorProduct.dualDistribEquiv_tmul_tmul]
    rw [D.leibniz]
    simp only [smul_eq_mul]
    ring
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Finite projectivity earns the actual native dual tensor equivalence and its coefficient connection transport. -/
theorem dualDistribEquiv_transport (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D) :
    Gauge.transport k A (TensorProduct.dualDistribEquiv A M N) D
        (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) (Induced.dualConnection k A D cN)) =
      Induced.dualConnection k A D (Induced.tensorConnection k A D cM cN) :=
  Induced.transport_unique k A (TensorProduct.dualDistribEquiv A M N) D _ _
    (dualDistribEquiv_connection k A D cM cN)

/-- The native finite-projective dual tensor equivalence retains actual curvature for all selected component connections. -/
theorem dualDistribEquiv_curvature (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆) :
    CoefficientConnection.curvature k A (Module.Dual A (M ⊗[A] N)) D E
        (Induced.dualConnection k A D (Induced.tensorConnection k A D cM cN))
        (Induced.dualConnection k A E (Induced.tensorConnection k A E eM eN))
        (Induced.dualConnection k A ⁅D, E⁆ (Induced.tensorConnection k A ⁅D, E⁆ rM rN)) =
      (TensorProduct.dualDistribEquiv A M N).conj
        (CoefficientConnection.curvature k A (Module.Dual A M ⊗[A] Module.Dual A N) D E
          (Induced.tensorConnection k A D (Induced.dualConnection k A D cM) (Induced.dualConnection k A D cN))
          (Induced.tensorConnection k A E (Induced.dualConnection k A E eM) (Induced.dualConnection k A E eN))
          (Induced.tensorConnection k A ⁅D, E⁆ (Induced.dualConnection k A ⁅D, E⁆ rM) (Induced.dualConnection k A ⁅D, E⁆ rN))) := by
  rw [← dualDistribEquiv_transport, ← dualDistribEquiv_transport,
    ← dualDistribEquiv_transport, Gauge.curvature_conjugation]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality
