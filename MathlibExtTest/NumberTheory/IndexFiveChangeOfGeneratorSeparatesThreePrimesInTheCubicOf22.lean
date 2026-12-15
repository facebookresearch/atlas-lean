/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IndexFiveChangeOfGeneratorSeparatesThreePrimesInTheCubicOf22

open MetaMathlibExt Polynomial

example :
    let b := AdjoinRoot.root (X ^ 3 + 2 * X ^ 2 + 4 * X - 2 : ℤ[X])
    (Algebra.adjoin ℤ {-b ^ 2 - b - 2}).toSubring.toAddSubgroup.index = 5 :=
  index_five_change_of_generator_separates_three_primes_in_the_cubic_of_22.2.2.2.1
