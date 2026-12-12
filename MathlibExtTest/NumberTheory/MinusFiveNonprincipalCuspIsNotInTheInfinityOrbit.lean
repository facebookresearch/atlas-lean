/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MinusFiveNonprincipalCuspIsNotInTheInfinityOrbit

open MetaMathlibExt Matrix

example : ¬∃ M : SpecialLinearGroup (Fin 2) (Zsqrtd (-5)),
    2*M 1 0=(1+Zsqrtd.sqrtd)*M 0 0 := minus_five_nonprincipal_cusp_is_not_in_the_infinity_orbit.2
