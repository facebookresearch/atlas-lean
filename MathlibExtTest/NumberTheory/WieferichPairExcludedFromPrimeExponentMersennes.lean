/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.WieferichPairExcludedFromPrimeExponentMersennes

open MetaMathlibExt

example : ¬3511 ∣ mersenne 13 :=
  (wieferich_pair_excluded_from_prime_exponent_mersennes.2.2.2.2.2.2 13 (by decide)).2
