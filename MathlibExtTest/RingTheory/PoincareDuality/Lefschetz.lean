/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.Lefschetz

/-! Tests for `MathlibExt.RingTheory.PoincareDuality.Lefschetz`. -/

@[expose] public section

open MathlibExt.RingTheory.PoincareDuality

#check @hodgeRiemannPairing
#check @hodgeRiemannPairing_apply
#check @hodgeRiemannPairing_isSymm
#check @hodgeRiemannForm_eq_restrict
#check @hodgeRiemannPairing_pow_mul
#check @hodgeRiemannPairing_mul_mul
#check @primitive
#check @mem_primitive
#check @primitive_le
#check @hodgeRiemannPairing_primitive_mul
#check @hodgeRiemannPairing_pow_mul_primitive
#check @hodgeRiemann_iff_primitive
#check @altDimSum
#check @altDimSum_zero
#check @altDimSum_succ
#check @IsPoincareDualityAlgebra.mul_mem_succ
#check @IsPoincareDualityAlgebra.lefschetz_mem
#check @IsPoincareDualityAlgebra.lefschetz_eq_zero_iff
#check @IsPoincareDualityAlgebra.nondegenerate_hodgeRiemannForm_iff
#check @IsPoincareDualityAlgebra.hardLefschetz_iff_injective
#check @IsPoincareDualityAlgebra.hardLefschetz_iff_nondegenerate
#check @IsPoincareDualityAlgebra.hardLefschetz_of_hodgeRiemann
#check @IsPoincareDualityAlgebra.primitive_zero
#check @IsPoincareDualityAlgebra.injOn_mulLeft
#check @IsPoincareDualityAlgebra.primitive_inf_map
#check @IsPoincareDualityAlgebra.primitive_sup_map
#check @IsPoincareDualityAlgebra.finrank_primitive_add
#check @IsPoincareDualityAlgebra.iSup_map_primitive
#check @IsPoincareDualityAlgebra.eq_zero_of_sum_pow_mul_primitive
#check @IsPoincareDualityAlgebra.sigPos_succ
#check @IsPoincareDualityAlgebra.hodgeRiemann_iff_signature
