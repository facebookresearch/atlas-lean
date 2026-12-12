/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.CSPGame
import Mathlib.Tactic.Linarith

/-!
# Sizes of product, power and padded games

Edge counts and alphabet sizes of `IGame.prod`, `IGame.pow` and the padding game, and a choice of
Dinur's powering parameter meeting the hypotheses of `dinurFinalCSP_properties`.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, §2.4; I. Dinur, "The PCP theorem by gap amplification", Journal of the ACM 54 (2007),
12:1-12:44.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open Cslib.Complexity.PCPTheorem

namespace IGame

/-- **Edge count of a product game.** `|(G.prod H).edges| = |G.edges| · |H.edges|`. -/
theorem prod_edges_length (G H : IGame) :
    (G.prod H).edges.length = G.edges.length * H.edges.length := by
  simp [prod, List.length_flatMap]

/-- **Edge count of a power game.** `|(G.pow k).edges| = |G.edges| ^ k`. -/
theorem pow_edges_length (G : IGame) (k : ℕ) : (G.pow k).edges.length = G.edges.length ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (G.prod (G.pow k)).edges.length = _
    rw [prod_edges_length, ih, pow_succ']

/-- **Left alphabet of a power game.** `(G.pow k).LA = G.LA ^ k`. -/
theorem pow_LA (G : IGame) (k : ℕ) : (G.pow k).LA = G.LA ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change G.LA * (G.pow k).LA = _
    rw [ih, pow_succ']

/-- **Right alphabet of a power game.** `(G.pow k).LB = G.LB ^ k`. -/
theorem pow_LB (G : IGame) (k : ℕ) : (G.pow k).LB = G.LB ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change G.LB * (G.pow k).LB = _
    rw [ih, pow_succ']

/-- **The padding game is well formed.** Its only edge `(0, 0, π)` has `0 < 1` on both sides. -/
theorem padGame_wellFormed (M : ℕ) : (padGame M).WellFormed := by
  intro e he
  cases he with
  | head => exact ⟨Nat.one_pos, Nat.one_pos⟩
  | tail _ h => cases h

/-- **The padding game is satisfiable when `M > 0`.** Any labeling makes its constant projection
pass. -/
theorem padGame_satisfiable (M : ℕ) (hM : 0 < M) : (padGame M).Satisfiable := by
  refine ⟨fun _ => (⟨0, hM⟩ : Fin M), fun _ => (0 : Fin 1), ?_⟩
  intro e he
  cases he with
  | head => rfl
  | tail _ h => cases h

/-- **Shape of a padded power game.** If `H` is well formed with at least one edge and nonempty
alphabets, then `(H.pow k).prod (padGame M)` is well formed, has at least one edge, has a nonempty
right alphabet and has left alphabet of size at least `M`. -/
theorem padded_pow_facts (H : IGame) (hH : H.WellFormed) (hpos : 0 < H.edges.length)
    (hLA : 0 < H.LA) (hLB : 0 < H.LB) (k M : ℕ) :
    ((H.pow k).prod (padGame M)).WellFormed ∧ 0 < ((H.pow k).prod (padGame M)).edges.length ∧
      0 < ((H.pow k).prod (padGame M)).LB ∧ M ≤ ((H.pow k).prod (padGame M)).LA := by
  refine ⟨prod_wellFormed _ _ (pow_wellFormed H hH k) (padGame_wellFormed M), ?_, ?_, ?_⟩
  · rw [prod_edges_length, pow_edges_length]
    exact Nat.mul_pos (Nat.pow_pos (n := k) hpos) Nat.one_pos
  · change 0 < (H.pow k).LB * 1
    rw [pow_LB]
    exact Nat.mul_pos (Nat.pow_pos (n := k) hLB) Nat.one_pos
  · change M ≤ (H.pow k).LA * M
    rw [pow_LA]
    exact Nat.le_mul_of_pos_left M (Nat.pow_pos (n := k) hLA)

end IGame

/-- **A valid powering parameter.** Some `t` satisfies `ampMinT ≤ t` and
`2 ≤ alphabetReduceSoundLoss · (ampConst E0 · ⌊√t⌋)`, the hypotheses of
`dinurFinalCSP_properties`. -/
theorem exists_dinur_t : ∃ t : ℕ, ampMinT ≤ t ∧
    2 ≤ alphabetReduceSoundLoss * (ampConst E0 * (Nat.sqrt t : ℚ)) := by
  have hc_pos : (0 : ℚ) < alphabetReduceSoundLoss * ampConst E0 :=
    mul_pos alphabetReduceSoundLoss_pos (ampConst_pos E0)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (alphabetReduceSoundLoss * ampConst E0))
  refine ⟨max ampMinT (N ^ 2), le_max_left _ _, ?_⟩
  have hsqrt : N ≤ Nat.sqrt (max ampMinT (N ^ 2)) :=
    Nat.le_sqrt.mpr (by rw [← sq]; exact le_max_right ampMinT (N ^ 2))
  have hsqrtQ : (N : ℚ) ≤ (Nat.sqrt (max ampMinT (N ^ 2)) : ℚ) := by exact_mod_cast hsqrt
  have h2 : 2 ≤ (alphabetReduceSoundLoss * ampConst E0) * (N : ℚ) := by
    have := (div_lt_iff₀ hc_pos).mp hN
    linarith
  have h3 := mul_le_mul_of_nonneg_left hsqrtQ hc_pos.le
  linarith

end Cslib.Complexity.Hastad
