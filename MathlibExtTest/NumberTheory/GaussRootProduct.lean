/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GaussRootProduct

open MathlibExt.NumberTheory Finset

example : ∏ x ∈ univ.filter (fun x : (ZMod 15)ˣ ↦ orderOf x = 4), x = 1 :=
  prod_units_of_order (by decide)

#print axioms prod_units_of_order
#print axioms gauss_prod_primitiveRoots
