/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LocalConjugaciesOfTheRootTenMatrixPair

open MetaMathlibExt

example : ∃ U : Matrix (Fin 2) (Fin 2) (ZMod 30), IsUnit U ∧
    U * !![3,10;1,3] = !![3,5;2,3] * U :=
  the_local_conjugacies_and_minimal_integral_intertwiners_for_the_root_ten_matrix_pair.1 30
    (by decide)
