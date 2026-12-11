/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourCompatibleSquareRootsOfSixtyOneModuloThreeTimesPowersOfFive

open MetaMathlibExt

example : ∀ z : ZMod 375, z ^ 2 = 61 ↔ z = 44 ∨ z = 169 ∨ z = 206 ∨ z = 331 :=
  four_compatible_square_roots_of_sixty_one_modulo_three_times_powers_of_five.2.2.2.1
