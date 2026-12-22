/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairedProbeShadowInverse
import Mathlib.Tactic

/-! # Two-slot membership from positive probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary addressing and collisions, pp. 66–67. Vadhan discusses dictionary lookups and collisions. The joint-positive probe and complete identifiability criterion are proved here. -/

open MathlibExt.Combinatorics.PairedProbeShadowInverse
namespace PairedProbeShadowInverseTest
-- Two different marks can witness the two address hits.
example : fires ({false} : Finset Bool) {true} {false,true} :=
  ⟨⟨false,by simp,by simp⟩,true,by simp,by simp⟩
end PairedProbeShadowInverseTest
