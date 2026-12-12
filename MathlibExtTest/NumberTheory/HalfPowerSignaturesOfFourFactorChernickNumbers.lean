/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HalfPowerSignaturesOfFourFactorChernickNumbers

open MetaMathlibExt

example : Nat.card {a : (ZMod 63973)ˣ //
    a.val ^ 31986 = (jacobiSym a.val.val 63973 : ZMod 63973)} = 5832 :=
  euler_jacobi_counts_chernick_one_and_fifty_six.1

example : Nat.card {a : (ZMod 461574735553)ˣ //
    a.val ^ 230787367776 = (jacobiSym a.val.val 461574735553 : ZMod 461574735553)} =
      229419122688 := euler_jacobi_counts_chernick_one_and_fifty_six.2
