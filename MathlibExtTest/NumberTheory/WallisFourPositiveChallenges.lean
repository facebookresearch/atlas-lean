/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WallisFourPositiveChallenges

open MetaMathlibExt

example (x y : ℤ) (hx : 0 < x) (hy : 0 < y) : x ^ 3 - y ^ 3 ≠ 20 :=
  (wallis_four_positive_diophantine_challenges x y hx hy).2.2.1
