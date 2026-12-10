/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Daily balance of the bile salt pool -/

namespace Domains.Biology.Biochemistry.DailyBileSaltPoolBalance

/-- **Daily balance of the bile salt pool.** In a one-day bookkeeping model, let
`P > 0` be the start-of-day pool in grams, `N > 0` the daily recycling frequency,
`0 < f < 1` the fraction lost on each pass, and `S ≥ 0` daily synthesis in grams.
All four quantities are real numbers; `N` is a real-valued daily frequency.
Each pass secretes the start-of-day pool, so daily secretion is `D = N * P`.
With no other gains or losses, daily fecal loss is `L = f * D` and the end-of-day
pool is `PEnd = P + S - L`. Then `L = f * D = f * N * P` and the daily pool
change is `PEnd - P = S - f * N * P`. The pool is unchanged exactly when
`S = L`, equivalently `S = f * N * P`. In that steady state, the fraction lost
is `f = S / D = S / (N * P)` and the fraction reabsorbed is `1 - S / D`.

Sources: E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli,
Lippincott Illustrated Reviews: Biochemistry, 9th ed., Wolters Kluwer, 2025,
Chapter 18, Section V.D, "Enterohepatic circulation";
T. Q. de Aguiar Vallim, E. J. Tarling and P. A. Edwards,
"Pleiotropic Roles of Bile Acids in Metabolism", Cell Metabolism 17(5) (2013),
657–669, section "Bile Acid Synthesis and the Enterohepatic Circulation",
https://doi.org/10.1016/j.cmet.2013.03.013. -/
public theorem daily_bile_salt_pool_balance
    (P N f S : ℝ) (hP : 0 < P) (hN : 0 < N)
    (hf_pos : 0 < f) (hf_lt_one : f < 1) (hS : 0 ≤ S) :
    let D := N * P
    let L := f * D
    let PEnd := P + S - L
    (L = f * D ∧ L = f * N * P ∧ PEnd - P = S - f * N * P) ∧
    ((PEnd = P ↔ S = L) ∧ (PEnd = P ↔ S = f * N * P)) ∧
    (PEnd = P →
      f = S / D ∧ f = S / (N * P) ∧ 1 - f = 1 - S / D) := by
  -- Keep the physical hypotheses of the stated model, although the identities are algebraic.
  have _ : 0 < f ∧ f < 1 ∧ 0 ≤ S := ⟨hf_pos, hf_lt_one, hS⟩
  dsimp only
  have hD : N * P ≠ 0 := (mul_pos hN hP).ne'
  have hL : f * (N * P) = f * N * P := (mul_assoc f N P).symm
  refine ⟨⟨rfl, hL, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hL]
    ring
  · constructor <;> intro h <;> linarith only [h]
  · rw [hL]
    constructor <;> intro h <;> linarith only [h]
  · intro h
    have hFrac : f = S / (N * P) := (eq_div_iff hD).2 (by linarith only [h])
    exact ⟨hFrac, hFrac, congrArg (fun x : ℝ => 1 - x) hFrac⟩

end Domains.Biology.Biochemistry.DailyBileSaltPoolBalance
