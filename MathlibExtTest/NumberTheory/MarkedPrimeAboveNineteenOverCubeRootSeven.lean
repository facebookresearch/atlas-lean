/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MarkedPrimeAboveNineteenOverCubeRootSeven

open MetaMathlibExt NumberField Module
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (x w y : 𝓞 K)
    (A : x ^ 3 = 7) (B : w ^ 2 + w + 1 = 0) (Y : 3 * y = (w - 1) * (1 - x) ^ 2)
    (e : Basis (Fin 6) ℤ (𝓞 K)) (E : ⇑e = ![1, x, y, w, w * x, w * y]) :
    Algebra.norm ℤ (y-1)=532 := by
  obtain ⟨_,_,_,_,N,_⟩ :=
    the_marked_prime_above_nineteen_in_the_splitting_field_of_x_cubed_minus_seven x w y A B Y e E
  exact N
