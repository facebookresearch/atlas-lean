/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.ZeroError

open MathlibExt.Computability.CommunicationComplexity

-- Positive-width equality loses its bounded-error speedup at exactly zero error.
example {n : ℕ} (hn : 1 ≤ n) : randComplexity (eqFn n) 0 = n + 1 := by
  rw [randComplexity_zero_eq_commComplexity, commComplexity_eqFn hn]

example : randComplexity (eqFn 0) 0 = 0 := by
  rw [randComplexity_zero_eq_commComplexity, commComplexity_eqFn_zero]
