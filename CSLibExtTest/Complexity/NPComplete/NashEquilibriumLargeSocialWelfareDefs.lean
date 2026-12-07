/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NashEquilibriumLargeSocialWelfareDefs
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.NashEquilibriumLargeSocialWelfare

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Convexity MathlibExt.GameTheory.MixedNashExistence
open Convexity MathlibExt.GameTheory.MixedNashExistence

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NashEquilibriumLargeSocialWelfareInstance) :
    nashEquilibriumLargeSocialWelfareDec (bitEncode i) = true ↔
      WellFormed i ∧ NashEquilibriumLargeSocialWelfareFeasible i := by
  simp [nashEquilibriumLargeSocialWelfareDec, bitDecode_bitEncode]

/-- The instance type. -/
private abbrev Inst : Type := NashEquilibriumLargeSocialWelfareInstance

/-- A payoff that is the same at every pure profile is also the expected payoff. -/
private theorem expectedPayoff_const {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] (u : ι → (∀ i, A i) → ℝ) (σ : ∀ i, StdSimplex ℝ (A i)) (p : ι)
    (c : ℝ) (h : ∀ a, u p a = c) : expectedPayoff u σ p = c := by
  unfold expectedPayoff
  simp_rw [h, ← Finset.sum_mul]
  rw [← Fintype.prod_sum]
  simp [StdSimplex.total_of_fintype]

/-- The `1 × 1` game with payoff `a` to player 1 and `b` to player 2, and last component `k`. -/
private abbrev game (a b : ℕ) (k : RatCode) : Inst := (1, 1, [[((a, 0), 1)]], [[((b, 0), 1)]], k)

/-- A pure strategy of a `1 × 1` game is the strategy `0`. -/
private theorem strategy_zero {a b : ℕ} {k : RatCode} (p : Fin 2) (x : Strategy (game a b k) p) :
    (x : ℕ) = 0 := by
  have h : (x : ℕ) < 1 := by
    have := x.2
    split at this <;> exact this
  omega

/-- Every pure profile of the `1 × 1` game pays `a` to player 1 and `b` to player 2. -/
private theorem utility_game (a b : ℕ) (k : RatCode) (q : ∀ p, Strategy (game a b k) p) :
    utility (game a b k) 0 q = a ∧ utility (game a b k) 1 q = b := by
  simp [utility, ratValue]

/-- Both players of the `1 × 1` game have a strategy. -/
private instance (a b : ℕ) (k : RatCode) (p : Fin 2) : Nonempty (Strategy (game a b k) p) :=
  ⟨⟨0, by simp⟩⟩

/-- `ratValue` reads `((a, b), q)` as `(a - b) / q`, and as `0` when `q = 0`. -/
example : ratValue ((1, 3), 2) = -1 ∧ ratValue ((5, 0), 0) = 0 := by
  constructor <;> norm_num [ratValue]

/-- The `1 × 1` game paying `1` and `2` is well formed. -/
private theorem game_wellFormed (k : RatCode) (hk : 0 < k.2) :
    WellFormed (game 1 2 k) :=
  ⟨Nat.one_pos, Nat.one_pos, by unfold IsMatrix; dsimp only; decide,
    by unfold IsMatrix; dsimp only; decide, hk⟩

/-- Every equilibrium of the `1 × 1` game paying `1` and `2` has social welfare `3`: accepted. -/
example : nashEquilibriumLargeSocialWelfareDec (bitEncode (game 1 2 ((3, 0), 1))) = true := by
  obtain ⟨σ, hσ⟩ := exists_isMixedNash (utility (game 1 2 ((3, 0), 1)))
  refine (dec_bitEncode _).2 ⟨game_wellFormed _ (by decide), σ, hσ, ?_⟩
  rw [expectedPayoff_const _ σ 0 ((1 : ℕ) : ℝ) fun q => (utility_game 1 2 _ q).1,
    expectedPayoff_const _ σ 1 ((2 : ℕ) : ℝ) fun q => (utility_game 1 2 _ q).2]
  norm_num [ratValue]

/-- The social welfare is `3` in every equilibrium, below the bound `4`. -/
private theorem game_infeasible :
    ¬ NashEquilibriumLargeSocialWelfareFeasible (game 1 2 ((4, 0), 1)) := by
  rintro ⟨σ, -, h⟩
  rw [expectedPayoff_const _ σ 0 ((1 : ℕ) : ℝ) fun q => (utility_game 1 2 _ q).1,
    expectedPayoff_const _ σ 1 ((2 : ℕ) : ℝ) fun q => (utility_game 1 2 _ q).2] at h
  norm_num [ratValue] at h

/-- The decision problem rejects the well-formed `1 × 1` game with the larger bound. -/
example : WellFormed (game 1 2 ((4, 0), 1)) ∧
    nashEquilibriumLargeSocialWelfareDec (bitEncode (game 1 2 ((4, 0), 1))) = false := by
  refine ⟨game_wellFormed _ (by decide), ?_⟩
  cases h : nashEquilibriumLargeSocialWelfareDec (bitEncode (game 1 2 ((4, 0), 1)))
  · rfl
  · exact absurd ((dec_bitEncode _).1 h).2 game_infeasible

/-- A zero denominator in the bound is malformed, although the bound then reads as `0`. -/
example : NashEquilibriumLargeSocialWelfareFeasible (game 1 2 ((5, 0), 0)) ∧
    ¬ WellFormed (game 1 2 ((5, 0), 0)) := by
  obtain ⟨σ, hσ⟩ := exists_isMixedNash (utility (game 1 2 ((5, 0), 0)))
  refine ⟨⟨σ, hσ, ?_⟩, fun h => absurd h.2.2.2.2 (by decide)⟩
  rw [expectedPayoff_const _ σ 0 ((1 : ℕ) : ℝ) fun q => (utility_game 1 2 _ q).1,
    expectedPayoff_const _ σ 1 ((2 : ℕ) : ℝ) fun q => (utility_game 1 2 _ q).2]
  norm_num [ratValue]

/-- A payoff matrix with too many columns is malformed. -/
example :
    ¬ WellFormed ((1, 1, [[((1, 0), 1), ((1, 0), 1)]], [[((2, 0), 1)]], ((3, 0), 1)) : Inst) :=
  fun h => absurd h.2.2.1 (by unfold IsMatrix; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : nashEquilibriumLargeSocialWelfareDec [true] = false := by
  have h : bitDecode (α := NashEquilibriumLargeSocialWelfareInstance) [true] = none := rfl
  simp [nashEquilibriumLargeSocialWelfareDec, h]

end MetaMathlibExt.Complexity.NPComplete.NashEquilibriumLargeSocialWelfare
