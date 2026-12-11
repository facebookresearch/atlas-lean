/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeHeegnerRingsNotEuclidean

open MetaMathlibExt NumberField Ideal
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (ht : t ^ 2 = -67) (b : 𝓞 K) (hb : b ≠ 0) (hnu : ¬IsUnit b) :
    4 ≤ Nat.card (𝓞 K ⧸ span {b}) :=
  (three_heegner_rings_not_euclidean hK 67 (by decide) t (by simpa using ht)).2.1 b hb hnu
