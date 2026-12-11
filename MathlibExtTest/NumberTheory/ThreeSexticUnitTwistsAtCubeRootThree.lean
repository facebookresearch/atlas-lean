/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeSexticUnitTwistsAtCubeRootThree

open NumberField Module MetaMathlibExt
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (x w y : 𝓞 K) (A : x ^ 3 = 3)
    (W : w ^ 2 + w + 1 = 0) (Y : x * y = w - 1) (e : Basis (Fin 6) ℤ (𝓞 K))
    (E : ⇑e = ![1, x, x ^ 2, y, x * y, x ^ 2 * y]) :
    let u := 1+x+x^2+(2+x+x^2)*y
    (Algebra.adjoin ℤ {w*u}).toSubring.toAddSubgroup.index=320 := by
  have h :=
    the_three_root_of_unity_twists_of_a_sextic_unit_in_the_splitting_field_of_x_cubed_minus_three
      x w y A W Y e E 1
  exact h.2.2.1
