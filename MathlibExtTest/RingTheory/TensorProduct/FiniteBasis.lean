/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.StdBasis
import MathlibExt.RingTheory.TensorProduct.FiniteBasis

/-!
# Scalar extension of a product algebra

The second basis vector of the product algebra `ℤ × ℤ` is idempotent, not square-zero.
The same structure constant is visible after reduction modulo two.
-/

open scoped BigOperators TensorProduct
open Module

noncomputable section

private abbrev W := Fin 2 → ℤ

private def basis : Basis (Fin 2) ℤ W := Pi.basisFun ℤ (Fin 2)

private def augmentation : W →ₐ[ℤ] ℤ := Pi.evalAlgHom ℤ (fun _ : Fin 2 ↦ ℤ) 0

private lemma augmentation_coord (z : W) : augmentation z = basis.repr z 0 := by
  simp [augmentation, basis, Pi.basisFun_repr]

example : basis.mulCoeff 1 1 1 = 1 := by
  simp [Module.Basis.mulCoeff, basis, Pi.basisFun_apply]

example : (basis.baseChange (ZMod 2)).equivFun ((1 : ZMod 2) ⊗ₜ[ℤ] basis 1) 1 = 1 := by
  simp [basis.baseChange_equivFun_tmul]

example (x y : ZMod 2 ⊗[ℤ] W) :
    (basis.baseChange (ZMod 2)).equivFun (x * y) 1 =
      (basis.baseChange (ZMod 2)).equivFun x 1 * (basis.baseChange (ZMod 2)).equivFun y 1 := by
  rw [basis.baseChange_equivFun_mul]
  simp [Module.Basis.mulCoeff, basis, Pi.basisFun_repr, Pi.basisFun_apply, Pi.single_apply]

example (x : ZMod 2 ⊗[ℤ] W) :
    augmentation.baseChangeAugmentation (ZMod 2) x = (basis.baseChange (ZMod 2)).equivFun x 0 :=
  augmentation.baseChangeAugmentation_eq_equivFun (ZMod 2) basis 0 augmentation_coord x

example (x : ℤ ⊗[ℤ] W) :
    (basis.baseChange (ZMod 2)).equivFun
      (Algebra.TensorProduct.map (Algebra.ofId ℤ (ZMod 2)) (AlgHom.id ℤ W) x) 1 =
      algebraMap ℤ (ZMod 2) ((basis.baseChange ℤ).equivFun x 1) :=
  basis.baseChange_equivFun_map ℤ (Algebra.ofId ℤ (ZMod 2)) x 1

section ArbitraryAugmentation

variable {K W A : Type*} [CommRing K] [CommRing W] [Algebra K W] [CommRing A] [Algebra K A]
  (ε : W →ₐ[K] K)

example : RingHom.ker (ε.baseChangeAugmentation A).toRingHom =
    Ideal.map (Algebra.TensorProduct.includeRight : W →ₐ[K] A ⊗[K] W).toRingHom
      (RingHom.ker ε.toRingHom) :=
  ε.ker_baseChangeAugmentation A

example (n : ℕ) (h : RingHom.ker ε.toRingHom ^ n = ⊥) :
    RingHom.ker (ε.baseChangeAugmentation A).toRingHom ^ n = ⊥ :=
  ε.ker_baseChangeAugmentation_pow_eq_bot A n h

end ArbitraryAugmentation
