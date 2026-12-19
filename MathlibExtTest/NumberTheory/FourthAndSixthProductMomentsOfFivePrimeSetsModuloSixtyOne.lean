/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourthAndSixthProductMomentsOfFivePrimeSetsModuloSixtyOne

import Mathlib

open MetaMathlibExt

example : (([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).sublistsLen 5).length = 462 :=
  fourth_and_sixth_product_moments_of_five_prime_sets_modulo_sixty_one.1
