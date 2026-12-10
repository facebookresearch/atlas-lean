/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OeisA113255

/-!
# Tests for OEIS A113255

We apply the square theorem to odd-indexed terms beyond the initial values.
Source: OEIS A113255 (C. Dement, 2005), https://oeis.org/A113255.
-/

namespace MathlibExtTest.NumberTheory.OeisA113255

open MathlibExt.NumberTheory.OeisA113255Wanted

example : IsSquare (a 5) := conjecture_holds 2

example : IsSquare (a 9) := conjecture_holds 4

end MathlibExtTest.NumberTheory.OeisA113255
