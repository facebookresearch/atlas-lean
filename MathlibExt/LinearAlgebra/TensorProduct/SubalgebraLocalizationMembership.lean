/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Detecting subalgebra membership by localized tensor ranges

An element belongs to a subalgebra if its unit tensor belongs to the scalar-extension range
at every maximal ideal of the coefficient ring. The localized quotient of the underlying
module detects membership without requiring the subalgebra to be an ideal.
-/

public section

open scoped TensorProduct

namespace Subalgebra

/-- An element belongs to `P` exactly when its unit tensor lies in the range of scalar
extension of `P` at every maximal ideal of `R`. -/
theorem mem_iff_forall_tmul_mem_baseChange_atPrime {R A : Type*}
    [CommRing R] [Ring A] [Algebra R A] (P : Subalgebra R A) (a : A) :
    a ∈ P ↔ ∀ (m : Ideal R) [m.IsMaximal],
      (1 : Localization.AtPrime m) ⊗ₜ[R] a ∈ P.baseChange (Localization.AtPrime m) := by
  constructor
  · intro ha m hm
    exact Subalgebra.tmul_mem_baseChange ha _
  · intro h
    let Q := P.toSubmodule
    apply (Submodule.Quotient.mk_eq_zero (p := Q)).mp
    change Q.mkQ a = 0
    refine Module.eq_zero_of_localization_maximal
      (fun m [m.IsMaximal] ↦ Localization.AtPrime m ⊗[R] (A ⧸ Q))
      (fun m [m.IsMaximal] ↦ TensorProduct.mk R (Localization.AtPrime m) (A ⧸ Q) 1) _ ?_
    intro m hm
    let S := Localization.AtPrime m
    let f := Algebra.TensorProduct.map (AlgHom.id S S) P.val
    obtain ⟨z, hz⟩ := h m
    have hz' : f z = (1 : S) ⊗ₜ[R] a := hz
    have kill (w : S ⊗[R] P) : Q.mkQ.lTensor S (f w) = 0 := by
      induction w using TensorProduct.inductionOn with
      | tmul s p =>
        change s ⊗ₜ[R] Q.mkQ p.val = 0
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero (p := Q)).mpr p.property,
          TensorProduct.tmul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    change Q.mkQ.lTensor S ((1 : S) ⊗ₜ[R] a) = 0
    rw [← hz']
    exact kill z

end Subalgebra
