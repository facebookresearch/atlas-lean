/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.BigOperators.SeparableSum

@[expose] public section

/-!
# Tests for `MathlibExt.Algebra.BigOperators.SeparableSum`
-/

namespace MathlibExtTest.Algebra.BigOperators.SeparableSum

open MetaMathlibExt

-- A separable double sum factors.
example (K : ℤ) (B Q : Fin 3 → ℤ) :
    (∑ u, ∑ v, K * B u * Q v) = K * (∑ u, B u) * (∑ v, Q v) :=
  sum_separable K B Q

end MathlibExtTest.Algebra.BigOperators.SeparableSum
