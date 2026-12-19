/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OverordersAndTheConductorGluingClassInThePureCubicOfFortyFour

open MetaMathlibExt Polynomial

example : Irreducible (X ^ 3 + X ^ 2 - 7 * X - 13 : ℚ[X]) :=
  overorders_and_conductor_gluing_for_the_pure_cubic_of_forty_four.choose

set_option maxHeartbeats 800000 in
-- Project the two cubic equations from the full order and Picard-group statement.
example :
    let f : ℚ[X] := X ^ 3 + X ^ 2 - 7 * X - 13
    let _ir : Fact (Irreducible f) :=
      ⟨overorders_and_conductor_gluing_for_the_pure_cubic_of_forty_four.choose⟩
    let K := AdjoinRoot f
    ∃ α δ : NumberField.RingOfIntegers K, α ^ 3 = -44 ∧ 6 * δ = α ^ 2 - 2 * α - 2 := by
  let H := overorders_and_conductor_gluing_for_the_pure_cubic_of_forty_four.choose_spec
  exact ⟨H.choose, H.choose_spec.choose, H.choose_spec.choose_spec.2.1,
    H.choose_spec.choose_spec.2.2.1⟩
