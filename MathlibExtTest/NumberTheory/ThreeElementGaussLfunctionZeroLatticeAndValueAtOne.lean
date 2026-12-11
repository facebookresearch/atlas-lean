/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeElementGaussLfunctionZeroLatticeAndValueAtOne

open MetaMathlibExt Complex

example :
    let W (a b : ZMod 3) : ℂ :=
      (if a = 0 then 0 else if a = 1 then 1 else -1) * ZMod.stdAddChar (b / a)
    1 + (∑ a : ZMod 3, W a 1) * (3 : ℂ) ^ (-(1 : ℂ)) = 1 + I / Real.sqrt 3 :=
  three_element_gauss_lfunction_zero_lattice_and_value_at_one.2.2.1
