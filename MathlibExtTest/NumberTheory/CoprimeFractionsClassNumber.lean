/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CoprimeFractionsClassNumber

open NumberField

example {K : Type*} [Field K] [NumberField K] (hc : classNumber K = 1) (q : K) :
    ∃ a b : 𝓞 K, b ≠ 0 ∧ IsCoprime a b ∧ q = (a : K) / b :=
  (classNumber_one_iff_coprime_fractions K).mp hc q
