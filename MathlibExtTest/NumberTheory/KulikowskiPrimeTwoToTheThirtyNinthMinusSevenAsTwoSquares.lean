/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KulikowskiPrimeTwoToTheThirtyNinthMinusSevenAsTwoSquares

open MetaMathlibExt

example (a b : ℕ) (h : a ≤ b) (eq : a ^ 2 + b ^ 2 = 2 ^ 39 - 7) : (a,b) = (64045,738684) :=
  (kulikowski_prime_two_to_the_thirty_ninth_minus_seven_as_two_squares.2.2.2.2 a b h).mp eq
