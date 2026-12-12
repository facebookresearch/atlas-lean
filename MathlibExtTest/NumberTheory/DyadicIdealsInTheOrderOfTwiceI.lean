/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicIdealsInTheOrderOfTwiceI

open MetaMathlibExt

example : twiceImaginaryDyadicThick 1 * twiceImaginaryDyadicThick 1 =
    twiceImaginaryDyadicThick 3 :=
  (twice_imaginary_dyadic_products 1 1 (by decide) (by decide)).1

example (I : Ideal twiceImaginaryOrder) (h : I.toAddSubgroup.index = 2) :
    I = twiceImaginaryDyadicThick 1 := by
  rcases ((twice_imaginary_dyadic_ideals 1 (by decide)).1 I).mp h with h | ⟨h, _⟩
  · exact h
  · omega
