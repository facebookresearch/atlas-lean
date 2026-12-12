/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinaryPearsonKLRange
import Mathlib.Tactic.Linarith

open Set Real
open MathlibExt.InformationTheory (bernoulliKL bernoulliMass)
open MathlibExt.InformationTheory.FDivergence (fDiv)

example (ε : ℝ) (hε : 0 < ε) :
    ∃ p q : ℝ, p ∈ Ioo (0:ℝ) 1 ∧ q ∈ Ioo (0:ℝ) 1 ∧
      fDiv (fun u : ℝ => (u-1)^2) (bernoulliMass p) (bernoulliMass q) = 1 ∧
      0 < bernoulliKL p q ∧ bernoulliKL p q < ε := by
  let d := min (ε/2) (log 2/2)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hd₀ : 0 < d := lt_min (by linarith) (by linarith)
  have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
  have hdlog : d < log 2 := (min_le_right _ _).trans_lt (by linarith)
  have hm : d ∈ Ioo (0:ℝ) (log (1+1)) := by
    norm_num only [show (1:ℝ)+1 = 2 by norm_num]
    exact ⟨hd₀, hdlog⟩
  rw [← InformationTheory.binary_pearson_kl_range 1 (by norm_num)] at hm
  obtain ⟨p, q, hp, hq, hχ, he⟩ := hm
  exact ⟨p, q, hp, hq, hχ, he ▸ hd₀, he ▸ hdε⟩
