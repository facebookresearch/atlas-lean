/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeFrobeniusProfilesOfTheAlternatingSextic

open MetaMathlibExt Polynomial Module

example : let f := (X^6+15*X^2+18*X-20:ℤ[X]).map (Int.castRingHom ℚ)
    finrank ℚ f.SplittingField=360 :=
  three_frobenius_profiles_recognize_the_alternating_sextic_group.2.2.1
