/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheIndexThreeOverorderOfTheDiscriminantNineQuaternionOrder

import Mathlib

open MetaMathlibExt

example (a : Fin 4 → ℤ) : ∃! k : Fin 3, 3 ∣ a 2 - 2 * a 3 - (k.val : ℤ) :=
  the_index_three_overorder_of_the_discriminant_nine_quaternion_order.2.2.2.1 a
