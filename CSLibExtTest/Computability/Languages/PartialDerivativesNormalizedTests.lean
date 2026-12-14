/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.PartialDerivativesNormalized

/-!
# Tests for partial derivatives as normalized Brzozowski derivatives

The derivative of `a b + a` by `a` is `1 b + 1`, which splits into the two partial derivatives
`1 b` and `1`; and the identity applies to any expression.
-/

open RegularExpression

namespace CSLibExtTest.Computability.Languages.PartialDerivativesNormalizedTests

example : pset ((char true * char false + char true).deriv true) =
    {(1 : RegularExpression Bool) * char false, 1} := by
  rw [pset_deriv]
  decide

example (r : RegularExpression Bool) : pset (r.deriv false) = r.pder false :=
  pset_deriv r false

end CSLibExtTest.Computability.Languages.PartialDerivativesNormalizedTests
