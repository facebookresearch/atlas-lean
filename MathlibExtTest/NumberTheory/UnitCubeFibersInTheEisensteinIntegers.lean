/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.UnitCubeFibersInTheEisensteinIntegers

open NumberField MetaMathlibExt

example {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K]
    {ζ : K} (h : IsPrimitiveRoot ζ 3) (k : ℕ) :
    let A := 𝓞 K ⧸ Ideal.span {h.toInteger - 1} ^ (k + 1)
    ∀ v : Aˣ, {x : Aˣ | x ^ 3 = v ^ 3}.ncard = 3 ^ min k 3 :=
  (eisenstein_unit_cube_fibers h k).2.1
