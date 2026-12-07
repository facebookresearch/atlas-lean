/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.InducedConnectionCurvature
public import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Native unit, symmetry and associativity maps preserve tensor connections

The native tensor unit maps preserve the induced connection by
the original module Leibniz law. The native symmetry and associator
preserve its explicit sum of coefficient derivatives. These are
actual map equations proved by native tensor induction, not fields
of a new tensor connection structure.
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

/-- The native right tensor unit preserves the actual induced connection. -/
theorem tensorConnection_rid (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (x : M ⊗[A] A) :
    TensorProduct.rid A M ((tensorConnection k A D c (regularConnection k A D)).map x) =
      c.map (TensorProduct.rid A M x) := by
  refine TensorProduct.inductionOn x (fun m a => ?_) (fun x y hx hy => ?_)
  · rw [tensorConnection_tmul, map_add, TensorProduct.rid_tmul, TensorProduct.rid_tmul,
      TensorProduct.rid_tmul, c.leibniz]
    change a • c.map m + D a • m = D a • m + a • c.map m
    abel
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The native left tensor unit preserves the actual induced connection. -/
theorem tensorConnection_lid (D : Derivation k A A) (c : CoefficientConnection k A M D)
    (x : A ⊗[A] M) :
    TensorProduct.lid A M ((tensorConnection k A D (regularConnection k A D) c).map x) =
      c.map (TensorProduct.lid A M x) := by
  refine TensorProduct.inductionOn x (fun a m => ?_) (fun x y hx hy => ?_)
  · rw [tensorConnection_tmul, map_add, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
      TensorProduct.lid_tmul, c.leibniz]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The native tensor symmetry interchanges the two actual coefficient connections. -/
theorem tensorConnection_comm (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (x : M ⊗[A] N) :
    TensorProduct.comm A M N ((tensorConnection k A D cM cN).map x) =
      (tensorConnection k A D cN cM).map (TensorProduct.comm A M N x) := by
  refine TensorProduct.inductionOn x (fun m n => ?_) (fun x y hx hy => ?_)
  · rw [tensorConnection_tmul, map_add, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
      TensorProduct.comm_tmul, tensorConnection_tmul]
    abel
  · rw [map_add, map_add, map_add, map_add, hx, hy]

variable {P : Type w''} [AddCommGroup P] [Module k P] [Module A P]
  [SMulCommClass k A P] [IsScalarTower k A P]

/-- The native tensor associator preserves all three actual coefficient connection terms. -/
theorem tensorConnection_assoc (D : Derivation k A A)
    (cM : CoefficientConnection k A M D) (cN : CoefficientConnection k A N D)
    (cP : CoefficientConnection k A P D) (x : (M ⊗[A] N) ⊗[A] P) :
    TensorProduct.assoc A M N P
        ((tensorConnection k A D (tensorConnection k A D cM cN) cP).map x) =
      (tensorConnection k A D cM (tensorConnection k A D cN cP)).map
        (TensorProduct.assoc A M N P x) := by
  refine TensorProduct.inductionOn x (fun t p => ?_) (fun x y hx hy => ?_)
  · refine TensorProduct.inductionOn t (fun m n => ?_) (fun t u ht hu => ?_)
    · simp only [tensorConnection_tmul, map_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.assoc_tmul]
      abel
    · rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ht, hu]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
