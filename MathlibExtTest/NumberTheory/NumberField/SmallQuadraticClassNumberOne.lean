/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.SmallQuadraticClassNumberOne

open NumberField Module

-- The ramified prime 2 does not obstruct class number one in the real field of radicand 3.
example {K : Type*} [Field K] [NumberField K] (hd : finrank ℚ K = 2) (θ : K)
    (hθ : θ ^ 2 = 3) : IsPrincipalIdealRing (𝓞 K) :=
  classNumber_eq_one_iff.mp (classNumber_eq_one_of_small_radicand (d := 3) (θ := θ) hd
    (by decide) (by simpa using hθ))

#print axioms NumberField.classNumber_eq_one_of_small_radicand
