/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSkipRingPrefix
import CSLibExt.Computability.CookLevin

/-!
# Reading a ring's size and vertex base without consuming the metadata table

Given the compact variable ordinal, copy the ordered size word and sum the preceding vertex
blocks. Extract the next size and discard the remaining scratch word. The read-only table and
ordinal remain available for subsequent corner and apex-edge calculations.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The read-only table is at slot 8 and ordinal at 5; results are size at 1 and base at 3. -/
noncomputable def lookupRingRecord (l : Fin 9 ↪ K) : Program K Unit :=
  bind (copy (l 8) (l 0) (l 7)) fun _ =>
    bind (skipEarlierRings ((Fin.castLEEmb (by decide : 7 ≤ 9)).trans l)) fun _ =>
      bind (splitFrame (l 0) (l 1) (l 2)) (fun _ => clear (l 0))

/-- The actual lookup on an in-range ordinal returns the exact two values and restores all
of its work stacks. The bound charges the table copy, all skipped frames and cleanup. -/
theorem lookupRingRecord_run (l : Fin 9 ↪ K) (S : Store K) (sizes : List ℕ) (k N : ℕ)
    (hk : k < sizes.length) (hTable : S (l 8) = ringCountsWord sizes) (hN : (S (l 8)).length ≤ N)
    (hOrd : S (l 5) = cnt true k) (he : ∀ i : Fin 9, i ≠ 5 → i ≠ 8 → S (l i) = []) :
    Works (lookupRingRecord l) (k * (8 * N + 11) + k + 4 * N + 7) S
      (some ((), setTwo S (l 1) (l 3) (cnt true sizes[k])
        (cnt true (3 * (sizes.take k).sum)))) := by
  let p := (Fin.castLEEmb (by decide : 7 ≤ 9)).trans l
  let T := update S (l 0) (S (l 8))
  let b := 3 * (sizes.take k).sum
  let w := ringCountsWord (sizes.drop k)
  let w' := ringCountsWord (sizes.drop (k + 1))
  let U := setTwo S (l 0) (l 3) w (cnt true b)
  let V := setTwo U (l 0) (l 1) w' (cnt true sizes[k])
  have ne {i j : Fin 9} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy := copy_run (l 8) (l 0) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S (he 7 (by decide) (by decide))
  rw [he 0 (by decide) (by decide), List.append_nil] at hCopy
  have t₀ : T (p 0) = ringCountsWord sizes := (update_self _ _ _).trans hTable
  have tN : (T (p 0)).length ≤ N := by rw [t₀, ← hTable]; exact hN
  have hT (i : Fin 9) (hi : i ≠ 0) : T (l i) = S (l i) := update_of_ne (ne hi) _ _
  have tEmpty (i : Fin 9) (h0 : i ≠ 0) (h5 : i ≠ 5) (h8 : i ≠ 8) : T (l i) = [] :=
    (hT i h0).trans (he i h5 h8)
  have hSkip := skipEarlierRings_run p T sizes 0 k N hk.le t₀ tN
    (tEmpty 1 (by decide) (by decide) (by decide)) (tEmpty 2 (by decide) (by decide) (by decide))
    (tEmpty 3 (by decide) (by decide) (by decide)) (tEmpty 4 (by decide) (by decide) (by decide))
    ((hT 5 (by decide)).trans hOrd) (tEmpty 6 (by decide) (by decide) (by decide))
  have hU : skipRingPrefixStore p T sizes 0 k = U := by
    change setTwo T (l 0) (l 3) w (cnt true (0 + b)) = U
    simp only [T, U, setTwo, update_idem, Nat.zero_add]
  rw [hU] at hSkip
  have u₀ : U (l 0) = w := by simp [U, setTwo]
  have u₁ : U (l 1) = [] := by simp [U, setTwo, he 1 (by decide) (by decide)]
  have u₂ : U (l 2) = [] := by simp [U, setTwo, he 2 (by decide) (by decide)]
  have hSuffix : w = delimit (cnt true sizes[k]) ++ w' := by
    change ringCountsWord (sizes.drop k) = _
    rw [List.drop_eq_getElem_cons hk]
    rfl
  have hDecode : undelimit (U (l 0)) = some (cnt true sizes[k], w') :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr (u₀.trans hSuffix)
  have hSplit : Works (splitFrame (l 0) (l 1) (l 2)) ((U (l 0)).length + 2) U (some ((), V)) := by
    simpa only [hDecode, Option.map_some, u₁, List.append_nil] using splitFrame_run (l 0) (l 1)
      (l 2) (ne (by decide)) (ne (by decide)) (ne (by decide)) U u₂
  have hOut : update V (l 0) [] = setTwo S (l 1) (l 3) (cnt true sizes[k]) (cnt true b) := by
    funext x
    by_cases hx₀ : x = l 0
    · subst x; simp [setTwo, he 0 (by decide) (by decide)]
    by_cases hx₁ : x = l 1
    · subst x; simp [V, setTwo]
    by_cases hx₃ : x = l 3
    · subst x; simp [V, U, setTwo]
    simp only [V, U, setTwo, update_of_ne hx₀, update_of_ne hx₁, update_of_ne hx₃]
  have hv₀ : V (l 0) = w' := by simp [V, setTwo]
  have hClear := clear_run (l 0) V
  rw [hv₀, hOut] at hClear
  have hN₀ : (ringCountsWord sizes).length ≤ N := hTable ▸ hN
  have huLen : (U (l 0)).length ≤ N := u₀ ▸ (ringCountsWord_drop_length_le sizes k).trans hN₀
  have hvLen : w'.length ≤ N := (ringCountsWord_drop_length_le sizes (k + 1)).trans hN₀
  have hTail := bind_some (q := fun _ => clear (l 0)) hSplit hClear
  have hMiddle := bind_some (q := fun _ => bind (splitFrame (l 0) (l 1) (l 2))
    (fun _ => clear (l 0))) hSkip hTail
  have h := bind_some (q := fun _ => bind (skipEarlierRings p) fun _ =>
    bind (splitFrame (l 0) (l 1) (l 2)) (fun _ => clear (l 0))) hCopy hMiddle
  exact h.mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
