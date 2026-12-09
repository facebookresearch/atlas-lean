/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Iterated Rolle's theorem

Copied from a prior formalization in
`FormalizedPapers/Analysis/DickeSeelmannVeselic2022/HermiteUncertainty/Main.lean`.
See Dicke, Seelmann, and Veselić,
*Uncertainty principle for Hermite functions and null-controllability with sensor sets of
decaying density* ([arXiv:2201.11703](https://arxiv.org/abs/2201.11703)).
-/

public section

open scoped ContDiff

/-- If a smooth real function vanishes at `n + 1` strictly increasing points, its `n`th derivative
vanishes somewhere in the closed interval from the first point to the last. -/
theorem exists_iteratedDeriv_eq_zero_of_zeros (n : ℕ) (f : ℝ → ℝ) (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hz : ∀ i, f (x i) = 0) (hf : ContDiff ℝ ∞ f) :
    ∃ y ∈ Set.Icc (x 0) (x (Fin.last n)), iteratedDeriv n f y = 0 := by
  induction n generalizing f with
  | zero =>
    exact ⟨x 0, ⟨le_rfl, le_rfl⟩, hz 0⟩
  | succ n ih =>
    have hh (i : Fin (n + 1)) :
        ∃ y ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv f y = 0 := by
      apply exists_deriv_eq_zero (hx (Fin.castSucc_lt_succ (i := i))) hf.continuous.continuousOn
      rw [hz, hz]
    choose y hy hy0 using hh
    have hym : StrictMono y := by
      intro i j hij
      calc
        y i < x i.succ := (hy i).2
        _ ≤ x j.castSucc := hx.monotone (by exact_mod_cast hij)
        _ < y j := (hy j).1
    obtain ⟨z, hz, hz0⟩ := ih (deriv f) y hym hy0
      ((contDiff_infty_iff_deriv.mp hf).2)
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · exact le_trans (by simpa using (hy 0).1.le) hz.1
    · exact le_trans hz.2 (by simpa using (hy (Fin.last n)).2.le)
    · simpa only [iteratedDeriv_succ'] using hz0
