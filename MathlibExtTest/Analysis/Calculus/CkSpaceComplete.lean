/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.CkSpaceComplete

open Set Filter Topology

-- The case `k = 0`, which the exercise does not cover: `|x - 1/2| + aₙ` has a corner, and the
-- differences `aₘ - aₙ` are constants, so a Cauchy sequence `aₙ` gives a `C⁰`-Cauchy sequence.
example (a : ℕ → ℝ) (ha : CauchySeq a) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 0 g (Icc 0 1) ∧ Tendsto (fun n ↦ ∑ i ∈ Finset.range 1,
      ⨆ x : Icc (0 : ℝ) 1, |iteratedDerivWithin i ((fun y : ℝ ↦ |y - 1 / 2| + a n) - g)
        (Icc 0 1) (x : ℝ)|) atTop (𝓝 0) := by
  refine CkSpaceComplete.exists_tendsto_normCk (k := 0) (f := fun n (y : ℝ) ↦ |y - 1 / 2| + a n)
    (fun n ↦ contDiffOn_zero.mpr (by fun_prop)) fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hx : ∀ x : Icc (0 : ℝ) 1, |iteratedDerivWithin 0 ((fun y : ℝ ↦ |y - 1 / 2| + a m) -
      fun y : ℝ ↦ |y - 1 / 2| + a n) (Icc 0 1) (x : ℝ)| = |a m - a n| := fun x ↦ by
    simp only [iteratedDerivWithin_zero, Pi.sub_apply]; ring_nf
  simp only [zero_add, Finset.sum_range_one]
  simp only [hx, ciSup_const]
  have := hN m hm n hn
  rw [Real.dist_eq] at this
  linarith

-- A constant sequence of `C¹` functions converges to its own value.
example (h : ℝ → ℝ) (hh : ContDiffOn ℝ 1 h (Icc 0 1)) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc 0 1) ∧ Tendsto (fun _ : ℕ ↦ ∑ i ∈ Finset.range 2,
      ⨆ x : Icc (0 : ℝ) 1, |iteratedDerivWithin i (h - g) (Icc 0 1) x|) atTop (𝓝 0) :=
  CkSpaceComplete.exists_tendsto_normCk (k := 1) (f := fun _ ↦ h) (fun _ ↦ hh)
    fun ε hε ↦ ⟨0, fun m _ n _ ↦ by simpa using hε⟩
