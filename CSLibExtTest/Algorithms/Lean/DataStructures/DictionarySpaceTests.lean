/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.DictionarySpace
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Tests for the information-theoretic space bound of a dictionary

Values of `infoBound` and `redundancy` on small universes, the ceiling-of-logarithm form of
`infoBound`, and a succinct and a non-succinct family of spaces for the universes
`Fin (n + 1)`, whose bound `⌈log₂ (n + 1)⌉` grows without bound.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DictionarySpace

open Filter Asymptotics

/-! ### The bound -/

-- `C(4, 2) = 6` two-element subsets of a four-element universe need `⌈log₂ 6⌉ = 3` bits.
example : infoBound (Fin 4) 2 = 3 := by decide

-- `C(10, 3) = 120` and `2 ^ 6 < 120 ≤ 2 ^ 7`.
example : infoBound (Fin 10) 3 = 7 := by decide

-- A power of two takes exactly its exponent: `C(8, 1) = 8 = 2 ^ 3`.
example : infoBound (Fin 8) 1 = 3 := by decide

-- Boundary cases: one subset (`n = 0`, or `n = |U|`) needs no bit.
example : infoBound (Fin 5) 0 = 0 := by decide
example : infoBound (Fin 5) 5 = 0 := by decide

-- No subset of size `3` in a two-element universe: `C(2, 3) = 0` and the bound is `0`.
example : infoBound (Fin 2) 3 = 0 := by decide

-- `infoBound U n` is the least `k` with `C(|U|, n) ≤ 2 ^ k`.
example (U : Type*) [Fintype U] (n k : ℕ) :
    infoBound U n ≤ k ↔ (Fintype.card U).choose n ≤ 2 ^ k :=
  Nat.clog_le_iff_le_pow (by norm_num)

-- `infoBound U n` is the ceiling `⌈log₂ C(|U|, n)⌉₊`, for every universe and size.
example (U : Type*) [Fintype U] (n : ℕ) :
    infoBound U n = ⌈Real.logb 2 ((Fintype.card U).choose n)⌉₊ := by
  simpa [infoBound] using (Real.natCeil_logb_natCast 2 ((Fintype.card U).choose n)).symm

/-! ### Redundancy -/

-- Seven bits for the two-element subsets of a four-element universe: redundancy `7 - 3 = 4`.
example : redundancy (Fin 4) 2 7 = 4 := by decide

-- One bit is fewer than the bound: the redundancy `1 - 3` is negative.
example : redundancy (Fin 4) 2 1 = -2 := by decide

-- A structure with redundancy `r` uses `B(U, n) + r` bits.
example (U : Type*) [Fintype U] (n s : ℕ) : (infoBound U n : ℤ) + redundancy U n s = s := by
  rw [redundancy]
  ring

/-! ### Succinctness -/

-- `IsSuccinct U s` says: for every `ε > 0`, eventually `|r n| ≤ ε B(U n, n)`.
example (U : ℕ → Type*) [∀ n, Fintype (U n)] (s : ℕ → ℕ) :
    IsSuccinct U s ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      |(redundancy (U n) n (s n) : ℝ)| ≤ ε * infoBound (U n) n := by
  simp [IsSuccinct, isLittleO_iff, Real.norm_eq_abs]

/-! A succinct and a non-succinct family for the universes `Fin (n + 1)`. -/

/-- The bound for the `n`-element subsets of `Fin (n + 1)` is `⌈log₂ (n + 1)⌉`. -/
private theorem infoBound_fin_succ (n : ℕ) : infoBound (Fin (n + 1)) n = Nat.clog 2 (n + 1) := by
  rw [infoBound, Fintype.card_fin, Nat.choose_succ_self_right]

/-- The bound for the `n`-element subsets of `Fin (n + 1)` tends to infinity. -/
private theorem tendsto_infoBound_fin_succ :
    Tendsto (fun n : ℕ ↦ (infoBound (Fin (n + 1)) n : ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.2 fun k ↦ ⟨2 ^ k, fun n hn ↦ ?_⟩)
  rw [infoBound_fin_succ, ← Nat.clog_pow 2 k (by norm_num)]
  exact Nat.clog_mono_right 2 (by omega)

-- One bit more than the bound, a redundancy of `1`, is succinct.
example : IsSuccinct (fun n ↦ Fin (n + 1)) (fun n ↦ infoBound (Fin (n + 1)) n + 1) := by
  have hr : (fun n ↦ (redundancy (Fin (n + 1)) n (infoBound (Fin (n + 1)) n + 1) : ℝ)) =
      fun _ ↦ (1 : ℝ) := by
    funext n
    simp [redundancy]
  rw [IsSuccinct, hr, isLittleO_const_left]
  exact Or.inr (tendsto_norm_atTop_atTop.comp tendsto_infoBound_fin_succ)

-- Twice the bound, a redundancy equal to the bound, is not succinct.
example : ¬IsSuccinct (fun n ↦ Fin (n + 1)) (fun n ↦ 2 * infoBound (Fin (n + 1)) n) := by
  have hr : (fun n ↦ (redundancy (Fin (n + 1)) n (2 * infoBound (Fin (n + 1)) n) : ℝ)) =
      fun n ↦ (infoBound (Fin (n + 1)) n : ℝ) := by
    funext n
    simp only [redundancy]
    push_cast
    ring
  rw [IsSuccinct, hr]
  refine isLittleO_irrefl (Eventually.frequently (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩))
  rw [infoBound_fin_succ, Nat.cast_ne_zero]
  exact (Nat.clog_pos (by norm_num) (by omega)).ne'

end Cslib.Algorithms.Lean.DictionarySpace
