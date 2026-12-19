/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Inverse images of subalgebras under flat scalar extension

The inverse image of a subalgebra is the kernel of the composite with the
underlying module quotient. Flat scalar extension preserves that kernel.
This identifies the actual tensor images on either side of the inverse-image operation.
-/

@[expose] public section

open scoped TensorProduct

namespace Subalgebra

variable {R B A D : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [Ring A] [Algebra R A] [Ring D] [Algebra R D] [Module.Flat R B]

/-- The image of the tensor of a subalgebra inverse image is the inverse image of the
extended subalgebra along the base-changed algebra map. No injectivity or surjectivity
of the original map is needed. -/
theorem range_tensorProduct_map_comap (g : A →ₐ[R] D) (U : Subalgebra R D) :
    (Algebra.TensorProduct.map (AlgHom.id B B) (U.comap g).val).range =
      (Algebra.TensorProduct.map (AlgHom.id B B) U.val).range.comap
        (Algebra.TensorProduct.map (AlgHom.id B B) g) := by
  let quotientMap := U.toSubmodule.mkQ
  have hker : (quotientMap.comp g.toLinearMap).ker = (U.comap g).toSubmodule := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hexact := Module.Flat.lTensor_exact B (quotientMap.comp g.toLinearMap).exact_subtype_ker_map
  have hrange := (LinearMap.exact_iff.mp hexact).symm
  rw [hker, LinearMap.lTensor_comp, LinearMap.ker_comp, lTensor_mkQ] at hrange
  ext z
  change z ∈ (((U.comap g).toSubmodule).subtype.lTensor B).range ↔
    g.toLinearMap.lTensor B z ∈ (U.toSubmodule.subtype.lTensor B).range
  exact SetLike.ext_iff.mp hrange z

end Subalgebra
