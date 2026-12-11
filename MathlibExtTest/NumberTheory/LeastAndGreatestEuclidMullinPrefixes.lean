/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastAndGreatestEuclidMullinPrefixes

open MetaMathlibExt

example : (12603664039 : ℕ) = 23 * 1607 * 340999 :=
  least_and_greatest_euclid_mullin_prefixes.2.2
