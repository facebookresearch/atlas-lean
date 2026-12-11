/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.ReversedReconstructedYule

@[expose] public section

open Phylogenetics.Reconstructed Real

private def halfSample : Parameters := ⟨2, 1, ⟨1/2, by norm_num⟩, by norm_num, by norm_num⟩

-- Incomplete sampling can yield an exactly linear clock: ψλ = λ − μ, even though μ ≠ 0.
example (t : ℝ) : halfSample.clock t = t := by
  change log (1 + (1 / 2 * 2) / (2 - 1) * (exp ((2 - 1) * t) - 1)) = t
  norm_num

-- A death threshold reached exactly at an event time is no longer counted as surviving.
example (z : Fin 1 → ℝ) (h : z 0 = 1) : reconstructed halfSample z 1 = 0 := by
  rw [(time_rescaling halfSample z (by norm_num : (0 : ℝ) ≤ 1)).1]
  change {i : Fin 1 | log (1 + (1 / 2 * 2) / (2 - 1) * (exp ((2 - 1) * 1) - 1)) < z i}.ncard = 0
  have hz : ∀ i, z i = 1 := fun i => Subsingleton.elim i 0 ▸ h
  simp [hz]
