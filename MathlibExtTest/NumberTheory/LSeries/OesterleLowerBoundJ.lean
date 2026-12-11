/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleLowerBoundJ

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleLowerBoundJ`. -/

namespace OesterleLowerBoundJTest

#check @MetaMathlibExt.OesterleFundamentalIdentity.closingAlphaSix_mul_le_norm_oesterleIntegral

open MetaMathlibExt.OesterleFundamentalIdentity in
#check @exists_closingAlphaSix_mul_le_norm_oesterleIntegral_of_fundamental

end OesterleLowerBoundJTest
