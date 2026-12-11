/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.MetricSpace.HolderSpaceComplete

open Set Filter Topology NNReal

-- The exercise's range `0 < α < 1`, here with `α = 1/2`.
example {f : ℕ → Icc (0 : ℝ) 1 → ℝ} (hf : ∀ n, MemHolder (1 / 2) (f n))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      (⨆ x, |f m x - f n x|) + (nnHolderNorm (1 / 2) (f m - f n) : ℝ) < ε) :
    ∃ g : Icc (0 : ℝ) 1 → ℝ, MemHolder (1 / 2) g ∧
      Tendsto (fun n ↦ (⨆ x, |f n x - g x|) + (nnHolderNorm (1 / 2) (f n - g) : ℝ)) atTop
        (𝓝 0) :=
  HolderSpaceComplete.exists_tendsto_holderNorm (by norm_num) hf hcauchy

-- A constant sequence converges to its own value.
example (h : Icc (0 : ℝ) 1 → ℝ) (hh : MemHolder (1 / 2) h) :
    ∃ g : Icc (0 : ℝ) 1 → ℝ, MemHolder (1 / 2) g ∧
      Tendsto (fun _ : ℕ ↦ (⨆ x, |h x - g x|) + (nnHolderNorm (1 / 2) (h - g) : ℝ)) atTop
        (𝓝 0) :=
  HolderSpaceComplete.exists_tendsto_holderNorm (f := fun _ ↦ h) (by norm_num) (fun _ ↦ hh)
    fun ε hε ↦ ⟨0, fun m _ n _ ↦ by simpa using hε⟩
