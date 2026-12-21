/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RandomHammingDistortion

open InformationTheory Finset

-- A single reproduction word for a two-bit uniform source has mean normalized distortion 1/2.
example :
    (∑ C : Fin 1 → Fin 2 → Bool,
        (∑ x, (((univ : Finset (Fin 1)).inf' ⟨0, mem_univ _⟩
          (fun i => hammingDist x (C i)) : ℕ) : ℝ)) / ((2:ℝ)^2 * 2)) /
      (Fintype.card (Fin 1 → Fin 2 → Bool) : ℝ) = (1 / 2 : ℝ) := by
  have exactAverage := (random_hamming_distortion 2 1 (by decide) (by decide)).1
  norm_num [sum_range_succ, Nat.choose] at exactAverage
  norm_num
  exact exactAverage
