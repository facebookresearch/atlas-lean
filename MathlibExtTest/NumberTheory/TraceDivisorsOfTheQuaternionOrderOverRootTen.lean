/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TraceDivisorsOfTheQuaternionOrderOverRootTen

import Mathlib

example : (Ideal.span ({(2 : Zsqrtd 10), ⟨0, 1⟩} : Set (Zsqrtd 10))) ^ 2 =
    Ideal.span ({(2 : Zsqrtd 10)} : Set (Zsqrtd 10)) :=
  MetaMathlibExt.trace_divisors_of_the_quaternion_order_over_root_ten.2.1
