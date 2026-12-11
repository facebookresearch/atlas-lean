/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.CubeRootTwoModFive

open Polynomial

-- The nonlinear residue factor really is a degree-two field extension.
example : Irreducible (X ^ 2 + 3 * X + 4 : (ZMod 5)[X]) :=
  NumberField.cubeRootTwo_mod_five.1

#print axioms NumberField.cubeRootTwo_mod_five
