/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.ConnectionTensorHom
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Actual product connections and native tensor distribution

The product coefficient connection is the native product of the
two ground-linear maps with its componentwise module Leibniz proof.
Its curvature is the product of the actual coefficient curvatures.
Native tensor distribution preserves the actual induced connection,
so it also gives an earned coefficient gauge transport equation.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w w' w''

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]
  {P : Type w''} [AddCommGroup P] [Module k P] [Module A P]
  [SMulCommClass k A P] [IsScalarTower k A P]

/-- The actual coefficient product connection uses the native ground-linear product map. -/
def productConnection (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) : CoefficientConnection k A (M × N) D where
  map := cM.map.prodMap cN.map
  leibniz a m := by
    apply Prod.ext
    · exact cM.leibniz a m.1
    · exact cN.leibniz a m.2

@[simp]
theorem productConnection_apply (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (m : M × N) :
    (productConnection k A D cM cN).map m = (cM.map m.1, cN.map m.2) := rfl

/-- The product connection has the actual native product curvature, with each bracket choice retained. -/
theorem productConnection_curvature (D E : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (eM : CoefficientConnection k A M E) (eN : CoefficientConnection k A N E)
    (rM : CoefficientConnection k A M ⁅D, E⁆) (rN : CoefficientConnection k A N ⁅D, E⁆) :
    CoefficientConnection.curvature k A (M × N) D E
        (productConnection k A D cM cN) (productConnection k A E eM eN)
        (productConnection k A ⁅D, E⁆ rM rN) =
      (CoefficientConnection.curvature k A M D E cM eM rM).prodMap
        (CoefficientConnection.curvature k A N D E cN eN rN) := by
  apply LinearMap.ext
  intro m
  apply Prod.ext <;> rfl

/-- Native tensor distribution preserves the actual product/tensor coefficient connection. -/
theorem tensorConnection_prodRight (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cP : CoefficientConnection k A P D) (x : M ⊗[A] (N × P)) :
    TensorProduct.prodRight A A M N P
        ((tensorConnection k A D cM (productConnection k A D cN cP)).map x) =
      (productConnection k A D (tensorConnection k A D cM cN) (tensorConnection k A D cM cP)).map
        (TensorProduct.prodRight A A M N P x) := by
  refine TensorProduct.inductionOn x (fun m n => ?_) (fun x y hx hy => ?_)
  · rcases n with ⟨n, p⟩
    simpa only [tensorConnection_tmul, productConnection_apply, map_add, TensorProduct.prodRight_tmul]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The actual coefficient connection is transported by the native tensor product-distribution equivalence. -/
theorem tensorConnection_prodRight_transport (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cP : CoefficientConnection k A P D) :
    Gauge.transport k A (TensorProduct.prodRight A A M N P) D
        (tensorConnection k A D cM (productConnection k A D cN cP)) =
      productConnection k A D (tensorConnection k A D cM cN) (tensorConnection k A D cM cP) :=
  transport_unique k A (TensorProduct.prodRight A A M N P) D _ _
    (tensorConnection_prodRight k A D cM cN cP)

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
