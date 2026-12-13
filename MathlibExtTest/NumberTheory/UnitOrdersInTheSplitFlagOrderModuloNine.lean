/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnitOrdersInTheSplitFlagOrderModuloNine

import Mathlib

open Finset

example : (univ.filter (fun x : ZMod 9 × ZMod 9 × ZMod 9 × ZMod 9 ↦
    decide (x.1.val % 3 ≠ 0 ∧ x.2.2.2.val % 3 ≠ 0) = true)).card = 2916 :=
  MetaMathlibExt.unit_orders_in_the_split_flag_order_modulo_nine.2.2.2.2.2.2.1
