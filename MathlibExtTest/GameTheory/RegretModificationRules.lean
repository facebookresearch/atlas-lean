/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.RegretModificationRules
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for regret against modification rules

1. Two actions and two rounds: round `0` plays action `0` with losses `(0, 1)`, round `1` plays
   action `1` with losses `(1, 0)`. Each switch from a played action to the other one gains `-1`,
   so the internal regret is `0`, attained only by the pairs `(a, a)`; against the switches with
   `a ≠ b` alone, the regret is `-1`.
2. Two actions and three rounds, playing action `0` every round against the losses `(1, 0)`,
   `(1, 0)` and `(0, 1)`: the internal regret is `1`, attained by switching `0` to `1`, and the
   regret against the constant maps is the external regret.
3. One action and one round with weight `2` and loss `1`: the regret against the constant maps is
   `0` while the external regret is `1`, so the identity with external regret needs the weights
   of each round to sum to `1`.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.RegretModificationRules

open MathlibExt.GameTheory.Regret

/-! ### Example 1: internal regret `0`, and `-1` without the identity -/

/-- Round `t` plays action `t`. -/
def altPlay : Fin 2 → Fin 2 → ℝ :=
  ![![1, 0], ![0, 1]]

/-- Losses `(0, 1)` in round `0` and `(1, 0)` in round `1`. -/
def altLoss : Fin 2 → Fin 2 → ℝ :=
  ![![0, 1], ![1, 0]]

theorem altPlay_sum (t : Fin 2) : ∑ i, altPlay t i = 1 := by
  fin_cases t <;> simp [altPlay, Fin.sum_univ_two]

/-- Each switch with `a ≠ b` gains `-1`, and each pair `(a, a)` gains `0`. -/
theorem alt_gain (a b : Fin 2) :
    ∑ t, altPlay t a * (altLoss t a - altLoss t b) = if a = b then 0 else -1 := by
  fin_cases a <;> fin_cases b <;> norm_num [altPlay, altLoss, Fin.sum_univ_two]

/-- The internal regret of example 1 is `0`. -/
theorem alt_internalRegret : internalRegret altPlay altLoss = 0 := by
  refine le_antisymm ?_ (internalRegret_nonneg altPlay altLoss)
  rw [internalRegret_eq_sup']
  refine Finset.sup'_le _ _ fun ab _ => ?_
  rw [alt_gain]
  split_ifs <;> norm_num

/-- The switches from one action to a different one. -/
abbrev Switch : Type := {ab : Fin 2 × Fin 2 // ab.1 ≠ ab.2}

instance : Nonempty Switch := ⟨⟨(0, 1), by decide⟩⟩

/-- Against the switches with `a ≠ b` alone, without the identity, the regret of example 1 is
`-1`. -/
theorem alt_switchRegret :
    modificationRegret (fun ab : Switch => Function.update id ab.1.1 ab.1.2) altPlay altLoss =
      -1 := by
  have hgain (ab : Switch) :
      ∑ t, ∑ i, altPlay t i * (altLoss t i - altLoss t (Function.update id ab.1.1 ab.1.2 i)) =
        -1 := by
    simp only [sum_mul_sub_update, alt_gain, ab.2, ite_false]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le _ _ fun ab _ => (hgain ab).le
  · rw [← hgain ⟨(0, 1), by decide⟩]
    exact le_modificationRegret (fun ab : Switch => Function.update id ab.1.1 ab.1.2) altPlay
      altLoss ⟨(0, 1), by decide⟩

/-! ### Example 2: internal regret `1` -/

/-- Action `0` is played in every round. -/
def zeroPlay : Fin 3 → Fin 2 → ℝ :=
  fun _ => ![1, 0]

/-- Losses `(1, 0)`, `(1, 0)` and `(0, 1)`. -/
def exLoss : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![1, 0], ![0, 1]]

/-- The internal regret of example 2 is `1`. -/
theorem zero_internalRegret : internalRegret zeroPlay exLoss = 1 := by
  have hgain (a b : Fin 2) : ∑ t, zeroPlay t a * (exLoss t a - exLoss t b) ≤ 1 := by
    fin_cases a <;> fin_cases b <;> norm_num [zeroPlay, exLoss, Fin.sum_univ_three]
  rw [internalRegret_eq_sup']
  refine le_antisymm (Finset.sup'_le _ _ fun ab _ => hgain ab.1 ab.2) ?_
  refine Finset.le_sup'_of_le _ (Finset.mem_univ ((0, 1) : Fin 2 × Fin 2)) ?_
  norm_num [zeroPlay, exLoss, Fin.sum_univ_three]

/-- In example 2 the weights of each round sum to `1`, so the regret against the constant maps
is the external regret. -/
theorem zero_const_eq_externalRegret :
    modificationRegret (Function.const (Fin 2)) zeroPlay exLoss =
      externalRegret zeroPlay exLoss :=
  modificationRegret_const_eq_externalRegret zeroPlay exLoss fun t => by
    simp [zeroPlay, Fin.sum_univ_two]

/-! ### Example 3: the constant maps need weights summing to `1` -/

/-- Weight `2` on the only action. -/
def doublePlay : Fin 1 → Fin 1 → ℝ :=
  fun _ _ => 2

/-- Loss `1` on the only action. -/
def unitLoss : Fin 1 → Fin 1 → ℝ :=
  fun _ _ => 1

/-- The regret against the constant maps of example 3 is `0`. -/
theorem double_const : modificationRegret (Function.const (Fin 1)) doublePlay unitLoss = 0 := by
  simp [modificationRegret, doublePlay, unitLoss]

/-- The external regret of example 3 is `1`. -/
theorem double_externalRegret : externalRegret doublePlay unitLoss = 1 := by
  norm_num [externalRegret, expectedLoss, cumulativeLoss, doublePlay, unitLoss]

/-- Without weights summing to `1` in each round, the regret against the constant maps need not be
the external regret. -/
theorem double_const_ne_externalRegret :
    modificationRegret (Function.const (Fin 1)) doublePlay unitLoss ≠
      externalRegret doublePlay unitLoss := by
  rw [double_const, double_externalRegret]
  norm_num

end MathlibExtTest.GameTheory.RegretModificationRules
