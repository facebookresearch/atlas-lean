/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RecursiveElasticNetVAR

/-! # Offset, bias correction, support re-entry and VAR time orientation -/

open Domains.Biology.RecursiveElasticNetVAR MathlibExt.Probability.Statistics.ElasticNet Set Matrix

noncomputable section

-- The paper's offset assigns a large but finite weight to a zero, and is insensitive to sign.
example : weight ⟨1 / 100000, by norm_num⟩ 0 = 100000 ∧
    weight ⟨1 / 100000, by norm_num⟩ (-1) = 100000 / 100001 := by norm_num [weight]

-- The unit-weight fit is zero, but with δ=2 the next finite threshold is only 1/2.
-- The objective is strictly lower at 1/8 than at 0, so zero cannot stay the minimizer.
private def singleLoss (w : ℝ) (b : Fin 1 → ℝ) : ℝ :=
  weightedObjective (fun _ : Fin 1 => ![1]) (fun _ => 3 / 4) 1 1 (fun _ => w) b

example : IsMinOn (singleLoss 1) univ 0 ∧
    ¬ IsMinOn (singleLoss (weight ⟨2, by norm_num⟩ 0)) univ 0 := by
  constructor
  · apply isMinOn_univ_iff.mpr
    intro b
    simp [singleLoss, weightedObjective, dotProduct]
    nlinarith [sq_nonneg (b 0), le_abs_self (b 0), abs_nonneg (b 0)]
  · intro h
    have hl := isMinOn_univ_iff.mp h ![1 / 8]
    norm_num [singleLoss, weightedObjective, dotProduct, weight, Fin.sum_univ_one] at hl

-- The corrected initialization with positive ridge reports twice a raw minimizing coefficient.
example {p : ℕ → Fin 1 → ℝ} (h : IsRecursiveFit (fun _ : Fin 1 => ![1]) (fun _ => 2)
    0 1 ⟨1, by norm_num⟩ true p) : p 0 0 = 2 := by
  obtain ⟨b, hb, he⟩ := h.1
  have hl := isMinOn_univ_iff.mp hb ![1]
  norm_num [weightedObjective, dotProduct, Fin.sum_univ_one] at hl
  have hb0 : b 0 = 1 := by nlinarith [sq_nonneg (b 0 - 1)]
  rw [he]; norm_num [hb0]

-- Lag row 0 comes from time 0; response gene 1 comes from time 1; B is read by column.
example (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (h : IsVARNetworkFit (N := 1) ![![1, 2], ![3, 4]] 0 0 (fun _ => ⟨1, by norm_num⟩)
      0 1 ⟨1, by norm_num⟩ false B) :
    IsRecursiveFit (fun _ : Fin 1 => ![1, 2]) (fun _ => 4) 0 1 ⟨1, by norm_num⟩ false
      (fun n i => B n i 1) := by
  let X : Matrix (Fin 1) (Fin 2) ℝ := fun t k =>
    (![![1, 2], ![3, 4]] t.castSucc k - 0) / 1
  let z : Fin 1 → ℝ := fun t => ![![1, 2], ![3, 4]] t.succ 1 - 0
  have hc : IsRecursiveFit X z 0 1 ⟨1, by norm_num⟩ false (fun n i => B n i 1) := h 1
  have hX : X = (fun _ : Fin 1 => ![1, 2] : Matrix (Fin 1) (Fin 2) ℝ) := by
    funext t k; fin_cases t; simp [X]
  have hz : z = fun _ => 4 := by funext t; fin_cases t; norm_num [z]
  exact hX ▸ hz ▸ hc

-- An off-diagonal coefficient represents the edge from its row to its column, not the reverse.
example : (0, 1) ∈ networkEdges (![![0, 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (1, 0) ∉ networkEdges (![![0, 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℝ) := by
  norm_num [networkEdges]
