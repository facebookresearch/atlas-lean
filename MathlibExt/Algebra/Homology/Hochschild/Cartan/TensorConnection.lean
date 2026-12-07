/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.HomConnection
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Actual A-balanced tensor coefficient connections

The sum ∇_M m⊗n+m⊗∇_N n is biadditive. Both module
Leibniz laws prove that it is A-balanced. The native
TensorProduct.liftAddHom constructs its additive descent; native
tensor induction proves ground linearity and module Leibniz.
No individual A-linearity of either connection is asserted.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open scoped TensorProduct

universe u v w w'

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]
  {N : Type w'} [AddCommGroup N] [Module k N] [Module A N]
  [SMulCommClass k A N] [IsScalarTower k A N]

/-- The actual tensor connection formula as a biadditive coefficient map. -/
def tensorPair (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) : M →+ N →+ (M ⊗[A] N) where
  toFun m :=
    { toFun n := cM.map m ⊗ₜ[A] n + m ⊗ₜ[A] cN.map n
      map_zero' := by simp only [map_zero, TensorProduct.tmul_zero, add_zero]
      map_add' n n' := by
        simp only [map_add, TensorProduct.tmul_add]
        abel }
  map_zero' := by
    ext n
    simp only [map_zero, TensorProduct.zero_tmul, add_zero, AddMonoidHom.zero_apply]
  map_add' m m' := by
    ext n
    simp only [map_add, TensorProduct.add_tmul, AddMonoidHom.add_apply]
    abel

/-- Both actual module Leibniz laws earn the A-balancing equation. -/
theorem tensorPair_balanced (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (a : A) (m : M) (n : N) :
    tensorPair k A D cM cN (a • m) n = tensorPair k A D cM cN m (a • n) := by
  change cM.map (a • m) ⊗ₜ[A] n + (a • m) ⊗ₜ[A] cN.map n =
    cM.map m ⊗ₜ[A] (a • n) + m ⊗ₜ[A] cN.map (a • n)
  rw [cM.leibniz, cN.leibniz]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  abel

/-- The actual additive tensor descent uses the native balanced universal property. -/
def tensorAddHom (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) : M ⊗[A] N →+ M ⊗[A] N :=
  TensorProduct.liftAddHom (tensorPair k A D cM cN) (tensorPair_balanced k A D cM cN)

/-- The actual descended tensor map retains the original two connection terms. -/
@[simp]
theorem tensorAddHom_tmul (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (m : M) (n : N) :
    tensorAddHom k A D cM cN (m ⊗ₜ[A] n) = cM.map m ⊗ₜ[A] n + m ⊗ₜ[A] cN.map n := rfl

/-- Native tensor induction earns the ground linearity of the balanced tensor descent. -/
theorem tensorAddHom_smul (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (r : k) (x : M ⊗[A] N) :
    tensorAddHom k A D cM cN (r • x) = r • tensorAddHom k A D cM cN x := by
  refine TensorProduct.inductionOn x (fun m n => ?_) (fun x y hx hy => ?_)
  · rw [TensorProduct.smul_tmul', tensorAddHom_tmul, tensorAddHom_tmul, map_smul]
    rw [smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
  · rw [smul_add, map_add, hx, hy, smul_add]

/-- The actual ground-linear tensor coefficient connection is constructed from the earned balanced descent. -/
def tensorConnection (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) : CoefficientConnection k A (M ⊗[A] N) D where
  map :=
    { toFun := tensorAddHom k A D cM cN
      map_add' := (tensorAddHom k A D cM cN).map_add
      map_smul' := tensorAddHom_smul k A D cM cN }
  leibniz a x := by
    refine TensorProduct.inductionOn x (fun m n => ?_) (fun x y hx hy => ?_)
    · change tensorAddHom k A D cM cN (a • (m ⊗ₜ[A] n)) =
        D a • (m ⊗ₜ[A] n) + a • tensorAddHom k A D cM cN (m ⊗ₜ[A] n)
      rw [TensorProduct.smul_tmul', tensorAddHom_tmul, tensorAddHom_tmul, cM.leibniz]
      simp only [TensorProduct.add_tmul, smul_add, TensorProduct.smul_tmul']
      abel
    · change tensorAddHom k A D cM cN (a • (x + y)) =
        D a • (x + y) + a • tensorAddHom k A D cM cN (x + y)
      rw [smul_add, map_add, hx, hy, smul_add, map_add, smul_add]
      abel

/-- The constructed tensor connection has its actual coefficient formula. -/
@[simp]
theorem tensorConnection_tmul (D : Derivation k A A) (cM : CoefficientConnection k A M D)
    (cN : CoefficientConnection k A N D) (m : M) (n : N) :
    (tensorConnection k A D cM cN).map (m ⊗ₜ[A] n) =
      cM.map m ⊗ₜ[A] n + m ⊗ₜ[A] cN.map n := rfl

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Induced
