/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.TensorConnectionCoherence

/-!
# Native gauge maps transport the actual Hom and tensor connections

The native Hom gauge is LinearEquiv.arrowCongr and the tensor
gauge is TensorProduct.congr. Their original coordinate formulas
intertwine the earned induced connections. Uniqueness of actual
connection transport gives the gauge equations, and the native
coefficient curvature conjugation retains all selected data.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w w' w₁ w₂

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]
  {M' : Type w₁} [AddCommGroup M'] [Module k M'] [Module A M']
  [SMulCommClass k A M'] [IsScalarTower k A M']
  {N' : Type w₂} [AddCommGroup N'] [Module k N'] [Module A N']
  [SMulCommClass k A N'] [IsScalarTower k A N']

/-- An actual coefficient intertwining equation determines the transported connection. -/
theorem transport_unique (g : M ≃ₗ[A] M') (D : Derivation k A A)
    (c : CoefficientConnection k A M D) (c' : CoefficientConnection k A M' D)
    (h : ∀ m, g (c.map m) = c'.map (g m)) : Gauge.transport k A g D c = c' := by
  apply Gauge.ext_map k A
  ext m'
  change g (c.map (g.symm m')) = c'.map m'
  simpa only [g.apply_symm_apply] using h (g.symm m')

/-- The native Hom gauge intertwines the actual induced Hom connections. -/
theorem homConnection_gauge_intertwines (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (f : M →ₗ[A] N) :
    LinearEquiv.arrowCongr g h ((homConnection k A D cM cN).map f) =
      (homConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN)).map
        (LinearEquiv.arrowCongr g h f) := by
  ext m'
  change h (cN.map (f (g.symm m')) - f (cM.map (g.symm m'))) =
    h (cN.map (h.symm (h (f (g.symm m'))))) -
      h (f (g.symm (g (cM.map (g.symm m')))))
  rw [h.symm_apply_apply, g.symm_apply_apply, map_sub]

/-- The native Hom gauge transports the actual induced connection, without a new Hom model. -/
theorem homConnection_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) :
    Gauge.transport k A (LinearEquiv.arrowCongr g h) D (homConnection k A D cM cN) =
      homConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN) :=
  transport_unique k A (LinearEquiv.arrowCongr g h) D _ _
    (homConnection_gauge_intertwines k A g h D cM cN)

/-- The native tensor gauge intertwines the actual balanced tensor connection. -/
theorem tensorConnection_gauge_intertwines (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (x : M ⊗[A] N) :
    TensorProduct.congr g h ((tensorConnection k A D cM cN).map x) =
      (tensorConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN)).map
        (TensorProduct.congr g h x) := by
  refine TensorProduct.inductionOn x (fun m n => ?_) (fun x y hx hy => ?_)
  · simp only [tensorConnection_tmul, map_add, TensorProduct.congr_tmul]
    rw [Gauge.intertwines, Gauge.intertwines]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The actual balanced tensor connection is transported by the native tensor gauge equivalence. -/
theorem tensorConnection_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) :
    Gauge.transport k A (TensorProduct.congr g h) D (tensorConnection k A D cM cN) =
      tensorConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN) :=
  transport_unique k A (TensorProduct.congr g h) D _ _
    (tensorConnection_gauge_intertwines k A g h D cM cN)

/-- Hom coefficient curvature has the actual native Hom gauge conjugation, with all selected connections retained. -/
theorem homConnection_curvature_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆) :
    CoefficientConnection.curvature k A (M' →ₗ[A] N') D E
        (homConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN))
        (homConnection k A E (Gauge.transport k A g E eM) (Gauge.transport k A h E eN))
        (homConnection k A ⁅D, E⁆ (Gauge.transport k A g ⁅D, E⁆ rM) (Gauge.transport k A h ⁅D, E⁆ rN)) =
      (LinearEquiv.arrowCongr g h).conj (CoefficientConnection.curvature k A (M →ₗ[A] N) D E
        (homConnection k A D cM cN) (homConnection k A E eM eN) (homConnection k A ⁅D, E⁆ rM rN)) := by
  rw [← homConnection_gauge, ← homConnection_gauge, ← homConnection_gauge,
    Gauge.curvature_conjugation]

/-- Tensor coefficient curvature has the actual native tensor gauge conjugation. -/
theorem tensorConnection_curvature_gauge (g : M ≃ₗ[A] M') (h : N ≃ₗ[A] N')
    (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆) :
    CoefficientConnection.curvature k A (M' ⊗[A] N') D E
        (tensorConnection k A D (Gauge.transport k A g D cM) (Gauge.transport k A h D cN))
        (tensorConnection k A E (Gauge.transport k A g E eM) (Gauge.transport k A h E eN))
        (tensorConnection k A ⁅D, E⁆ (Gauge.transport k A g ⁅D, E⁆ rM) (Gauge.transport k A h ⁅D, E⁆ rN)) =
      (TensorProduct.congr g h).conj (CoefficientConnection.curvature k A (M ⊗[A] N) D E
        (tensorConnection k A D cM cN) (tensorConnection k A E eM eN)
        (tensorConnection k A ⁅D, E⁆ rM rN)) := by
  rw [← tensorConnection_gauge, ← tensorConnection_gauge, ← tensorConnection_gauge,
    Gauge.curvature_conjugation]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
