/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.QaryEntropyInverse

open MathlibExt.InformationTheory Set

-- Evaluating the entropy at the selected preimage recovers every value, including the endpoints.
example {q : ℕ} (hq : 2 ≤ q) (y : Icc (0 : ℝ) 1) :
    Real.qaryEntropy q (qaryEntropyInv hq y) / Real.log q = y :=
  congrArg Subtype.val ((qaryEntropyInv hq).symm_apply_apply y)
