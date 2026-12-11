/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AReducibleSepticWithATranspositionAndAFiveCycle

open MetaMathlibExt Polynomial

example : Irreducible (X ^ 5 + X ^ 4 - X ^ 3 - 3 * X ^ 2 - X + 5 : ℚ[X]) :=
  a_reducible_septic_with_a_transposition_and_a_five_cycle.2.2.1
