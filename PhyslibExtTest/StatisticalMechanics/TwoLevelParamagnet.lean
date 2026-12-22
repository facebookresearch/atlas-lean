/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.StatisticalMechanics.TwoLevelParamagnet
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-level paramagnet

Zero field, the saturating magnetization in natural units, and the exported name.

## i. Overview

At zero field the magnetization vanishes for every admissible `N`, `μ₀`, `k` and `T`. With
`N = μ₀ = k = T = 1` the magnetization is `tanh B`; it is below its saturation value `1` and
increases from `B = 1` to `B = 2`. The exported name is the same theorem.
-/

open Real

namespace PhyslibExtTest.StatisticalMechanics.TwoLevelParamagnet

-- At zero field the magnetization vanishes.
example {N μ₀ k T : ℝ} (hN : 0 < N) (hμ : 0 < μ₀) (hk : 0 < k) (hT : 0 < T) :
    N * ∑ i, Chemistry.FiniteEnsembles.boltzmannProb
      (fun j => -(![1, -1] : Fin 2 → ℝ) j * μ₀ * 0) (1 / (k * T)) i *
        ((![1, -1] : Fin 2 → ℝ) i * μ₀) = 0 := by
  have h := WantedExt.Physics.twoLevel_paramagnet_magnetization hN hμ hk hT
  dsimp only at h
  rw [(h.1 0).2]
  simp

-- With `N = μ₀ = k = T = 1`, the magnetization at field `B` is `tanh B`.
example (B : ℝ) :
    1 * ∑ i, Chemistry.FiniteEnsembles.boltzmannProb
      (fun j => -(![1, -1] : Fin 2 → ℝ) j * 1 * B) (1 / (1 * 1)) i *
        ((![1, -1] : Fin 2 → ℝ) i * 1) = tanh B := by
  have h := WantedExt.Physics.twoLevel_paramagnet_magnetization
    (one_pos : (0 : ℝ) < 1) one_pos one_pos one_pos
  dsimp only at h
  rw [(h.1 B).2]
  simp

-- In the same units, the magnetization at `B = 1` is below saturation and below its value at
-- `B = 2`.
example :
    let M : ℝ → ℝ := fun B => 1 * ∑ i, Chemistry.FiniteEnsembles.boltzmannProb
      (fun j => -(![1, -1] : Fin 2 → ℝ) j * 1 * B) (1 / (1 * 1)) i *
        ((![1, -1] : Fin 2 → ℝ) i * 1)
    |M 1| < 1 ∧ M 1 < M 2 := by
  intro M
  have h := WantedExt.Physics.twoLevel_paramagnet_magnetization
    (one_pos : (0 : ℝ) < 1) one_pos one_pos one_pos
  exact ⟨lt_of_lt_of_eq (h.2.2.2.1 1) (mul_one 1), h.2.2.1 (by norm_num : (1 : ℝ) < 2)⟩

-- The exported name is the same theorem.
example : @PhyslibExt.Physics.twoLevel_paramagnet_magnetization =
    @WantedExt.Physics.twoLevel_paramagnet_magnetization :=
  rfl

end PhyslibExtTest.StatisticalMechanics.TwoLevelParamagnet
