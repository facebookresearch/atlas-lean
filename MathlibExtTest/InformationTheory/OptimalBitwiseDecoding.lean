/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.OptimalBitwiseDecoding

-- The two decoders optimize over different output alphabets; no decoder is required to optimize both.
example {M Y : Type*} [Fintype M] [Nonempty M] [Fintype Y] [DecidableEq M]
    (E : M → Fin 3 → Bool) (hd : ∀ i j, i ≠ j → 2 ≤ hammingDist (E i) (E j))
    (p : PMF (M × Y)) (b : Y → Fin 3 → Bool) (g : Y → M) :=
  InformationTheory.optimal_bitwise_vs_block (by decide : 0 < 3) E hd p b g
