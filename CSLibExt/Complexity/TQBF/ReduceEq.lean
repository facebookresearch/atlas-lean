/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.TQBF.ReducePoly

/-!
# The reduction to TQBF equals its explicit form

`reduce_eq`: `Machine.reduce c b x` is the canonical encoding of `Explicit.reduceN c b x`, the
formula with natural-number indices of `CSLibExt.Complexity.TQBF.ReducePoly`. The prefix, the
initial and acceptance clauses and the level clauses are rewritten directly; the step formula is
rewritten wire by wire, the gates of the step circuit with their inputs numbered by the block
positions and wire codes.
-/

@[expose] public section

namespace Cslib.Complexity.TQBF.Machine.Explicit

open Cslib.Turing.MultiTapeTM Cslib.Complexity.TQBF.Reach
open MetaMathlibExt MetaMathlibExt.BitstringEncoding Cslib.Logic.LegacyPL

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem flatMap_finRange {X : Type*} (n : ℕ) (F : ℕ → List X) :
    (List.finRange n).flatMap (fun j : Fin n => F j.val) = (List.range n).flatMap F := by
  rw [← map_val_finRange, List.flatMap_map]

theorem map_finRange {X : Type*} (n : ℕ) (F : ℕ → X) :
    (List.finRange n).map (fun j : Fin n => F j.val) = (List.range n).map F := by
  rw [← map_val_finRange, List.map_map]
  rfl

theorem range'_zero (n : ℕ) : List.range' 0 n = List.range n := List.range_eq_range'.symm

variable {k : ℕ} (c : Code k) (b : Bounds)

/-! ### The prefix -/

theorem qPrefix_eq (n : ℕ) :
    qPrefix (WN c b n) (IN b n) (GN c b n) =
      prefixN c b n (List.range (WN c b n)) (List.range (2 * WN c b n)) (List.range (IN b n))
        (List.range (GN c b n)) := by
  unfold qPrefix prefixN lvlsPref auxBase
  simp only [Nat.sub_zero, range'_zero]
  congr 1
  · simp [exBlock, range'_zero]
  · congr 1
    · apply List.flatMap_congr
      intro r _
      simp [lvlPref, exBlock, List.range'_eq_map_range, Function.comp_def, sLoc]
    · simp only [exBlock, List.range'_eq_map_range, List.map_map, Function.comp_def]
      rfl

/-! ### The level clauses -/

theorem lvlsMat_eq (n : ℕ) :
    lvlsMat (WN c b n) (IN b n) 0 = lvlN c b n (List.range (WN c b n)) (List.range (IN b n)) := by
  simp only [lvlsMat, lvlN, Nat.sub_zero, range'_zero]
  apply List.flatMap_congr
  intro r _
  unfold lvlMat
  rw [← flatMap_finRange]
  apply List.flatMap_congr
  intro j _
  cases r with
  | zero => simp [xLoc, yLoc, zLoc, wLoc, mLoc, sLoc]
  | succ r => simp [xLoc, yLoc, zLoc, wLoc, mLoc, sLoc]


/-! ### Initial and acceptance clauses -/

section Fixed

variable (x : List Bool)

/-- The parameters of the step circuit on `x`. -/
local notation "𝒫" => prmOf c b x

theorem P_W : (𝒫).W = WN c b x.length := rfl

theorem P_G : (𝒫).G = GN c b x.length := rfl

theorem levels_eq : b.levels x.length = IN b x.length := rfl

theorem P_N : (𝒫).N = c.stateBound := rfl

theorem P_m : (𝒫).m = x.length + 2 := rfl

theorem tape_cell_nil (z : ℤ) : Code.Tape.cell (([], []) : Code.Tape) z = none := by
  rcases z with z | z <;> rfl

theorem encF_init (j : Fin (𝒫).W) :
    (𝒫).encF Code.Config.init j = (decide ((j : ℕ) = 0) || decide ((j : ℕ) = c.stateBound + 1)) := by
  have hN := P_N c b x
  have hm := P_m c b x
  by_cases h : ∃ bt : (𝒫).B, bt.idx = j
  · obtain ⟨bt, rfl⟩ := h
    rw [Prm.encF_idx]
    show _ = (decide (bt.code = 0) || decide (bt.code = c.stateBound + 1))
    have fin : ∀ (P A B : Prop) [Decidable P] [Decidable A] [Decidable B], (P ↔ A ∨ B) →
        decide P = (decide A || decide B) := by
      intro P A B _ _ _ h
      rw [Bool.eq_iff_iff]
      simp [h]
    cases bt with
    | st q =>
      have hq := q.isLt
      simp only [Prm.enc, Code.Config.init, Option.some.injEq, Bit.code]
      exact fin _ _ _ (by omega)
    | ip p =>
      have hi : (Code.Config.init : Code.Config (𝒫).k).inputPos = 1 := rfl
      simp only [Prm.enc, Bit.code, hN, hi]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.or_eq_true]
      have := Code.zero_lt_stateBound c
      omega
    | cell i u bb =>
      simp only [Prm.enc, Code.Config.init, Bit.code, hN, hm, tape_cell_nil]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      cases bb <;> rfl
    | ow =>
      simp only [Prm.enc, Code.Config.init, Bit.code, hN, hm]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      rfl
    | ov =>
      simp only [Prm.enc, Code.Config.init, Bit.code, hN, hm]
      rw [decide_eq_false (by omega), decide_eq_false (by omega)]
      rfl
  · have h0 : (j : ℕ) ≠ 0 := by
      intro h0
      exact h ⟨.st ⟨0, Code.zero_lt_stateBound c⟩, Fin.ext (by simp [Bit.idx, Bit.code, h0])⟩
    have h1 : (j : ℕ) ≠ c.stateBound + 1 := by
      intro h1
      exact h ⟨.ip ⟨1, by rw [hm]; omega⟩, Fin.ext (by simp [Bit.idx, Bit.code, h1, hN])⟩
    unfold Prm.encF
    simp [h, h0, h1]

theorem initCNF_eq :
    initCNF (𝒫).W ((𝒫).encF Code.Config.init) = initN c (List.range (WN c b x.length)) := by
  unfold initCNF initN
  rw [← map_finRange]
  apply List.map_congr_left
  intro j _
  rw [encF_init]

theorem acc_eq :
    relabel ((𝒫).W + ·) [[(((Bit.ov : (𝒫).B).idx : ℕ), true)]] =
      [[(WN c b x.length + (c.stateBound + mN x.length + 1), true)]] := rfl

end Fixed

end Cslib.Complexity.TQBF.Machine.Explicit
