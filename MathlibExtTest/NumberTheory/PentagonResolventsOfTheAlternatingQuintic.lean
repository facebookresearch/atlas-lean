/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PentagonResolventsOfTheAlternatingQuintic

open Polynomial MetaMathlibExt

example : Irreducible (X^6-100*X^4+6000*X^2+32000*X+40000 : ℚ[X]) ∧
    Irreducible (X^6-100*X^4+6000*X^2-32000*X+40000 : ℚ[X]) :=
  ⟨the_two_pentagon_resolvents_of_the_alternating_quintic.2.2.1,
    the_two_pentagon_resolvents_of_the_alternating_quintic.2.2.2.1⟩
