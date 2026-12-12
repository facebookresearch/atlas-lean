/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryDigitNecklacesAtDenominatorsThatArePowersOfEleven

open MetaMathlibExt

example (v : ℤ_[3]) (hv : (v : ℚ_[3]) = -5 / 1331) :
    Nat.card {j : Fin 55 // v.padicDigit j.val = 2} = 17 :=
  ternary_digit_frequencies_at_powers_of_eleven.2 (2 : Fin 4) v (by norm_num at hv ⊢; exact hv)
    (2 : Fin 3)
