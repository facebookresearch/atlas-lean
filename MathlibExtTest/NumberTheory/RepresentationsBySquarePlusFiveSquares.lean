/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepresentationsBySquarePlusFiveSquares

open MetaMathlibExt

example : Nat.card {p : ℤ × ℤ // p.1^2+5*p.2^2=21}=8 ∧
    Nat.card {p : ℤ × ℤ // p.1^2+5*p.2^2=42}=0 := by
  constructor
  · exact (the_number_of_integral_representations_by_x_squared_plus_five_y_squared
      21 (by decide)).trans (by decide +kernel)
  · exact (the_number_of_integral_representations_by_x_squared_plus_five_y_squared
      42 (by decide)).trans (by decide +kernel)
