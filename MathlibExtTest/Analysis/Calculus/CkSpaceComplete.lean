/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.CkSpaceComplete

open Set Filter Topology

-- The exercise's setting `k ≥ 1`, here with `k = 2`.
example {f : ℕ → ℝ → ℝ} (hf : ∀ n, ContDiffOn ℝ 2 (f n) (Icc 0 1))
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∑ i ∈ Finset.range 3,
      ⨆ x : Icc (0 : ℝ) 1, |iteratedDerivWithin i (f m - f n) (Icc 0 1) x| < ε) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Icc 0 1) ∧ Tendsto (fun n ↦ ∑ i ∈ Finset.range 3,
      ⨆ x : Icc (0 : ℝ) 1, |iteratedDerivWithin i (f n - g) (Icc 0 1) x|) atTop (𝓝 0) :=
  CkSpaceComplete.exists_tendsto_normCk (k := 2) hf hcauchy

-- A constant sequence of `C¹` functions converges to its own value.
example (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Icc 0 1)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc 0 1) ∧ Tendsto (fun _ : ℕ ↦ ∑ i ∈ Finset.range 2,
      ⨆ x : Icc (0 : ℝ) 1, |iteratedDerivWithin i (h - g) (Icc 0 1) x|) atTop (𝓝 0) :=
  CkSpaceComplete.exists_tendsto_normCk (k := 1) (f := fun _ ↦ h) (fun _ ↦ hh)
    fun ε hε ↦ ⟨0, fun m _ n _ ↦ by simpa using hε⟩
