/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastConsecutiveSquarePairModuloEightHundredForty

open MetaMathlibExt

example : IsLeast {n : ℕ | 0<n ∧ (n:ZMod 43)≠0 ∧ IsSquare (n:ZMod 43) ∧
    (n+1:ZMod 43)≠0 ∧ IsSquare (n+1:ZMod 43)} 9 := by
  have H :=
    the_first_pair_of_consecutive_quadratic_residues_is_determined_modulo_eight_hundred_forty.1
      43 (by decide) (by decide)
  exact H
