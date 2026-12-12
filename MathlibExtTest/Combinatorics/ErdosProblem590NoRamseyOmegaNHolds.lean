/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.ErdosProblem590NoRamseyOmegaNHolds

/-!
# Concrete instances of the negative Ramsey statement

These examples exercise the first excluded exponent and a larger exponent.
Source: Erdős Problems #590, https://www.erdosproblems.com/590.
-/

open Cardinal Ordinal
open MathlibExt.Combinatorics.ErdosProblem590Wanted

universe u

namespace MathlibExtTest.Combinatorics.ErdosProblem590NoRamseyOmegaNHolds

example : ¬ OrdinalCardinalRamsey (ω ^ (3 : Ordinal.{u}))
    (ω ^ (3 : Ordinal.{u})) (3 : Cardinal.{u}) :=
  noRamseyOmegaN_holds (n := 3) (by decide)

example : ¬ OrdinalCardinalRamsey (ω ^ (4 : Ordinal.{u}))
    (ω ^ (4 : Ordinal.{u})) (3 : Cardinal.{u}) :=
  noRamseyOmegaN_holds (n := 4) (by decide)

end MathlibExtTest.Combinatorics.ErdosProblem590NoRamseyOmegaNHolds
