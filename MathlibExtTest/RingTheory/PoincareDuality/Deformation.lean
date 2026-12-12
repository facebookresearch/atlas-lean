/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PoincareDuality.Deformation

/-! Tests for `MathlibExt.RingTheory.PoincareDuality.Deformation`. -/

@[expose] public section

open MathlibExt.RingTheory.PoincareDuality

#check @IsPoincareDualityAlgebra.hodgeRiemann_of_isPreconnected
#check @IsPoincareDualityAlgebra.continuous_apply_segment_pow_mul
#check @IsPoincareDualityAlgebra.hodgeRiemann_of_segment
#check @satisfiesHodgeRiemann_eventually
