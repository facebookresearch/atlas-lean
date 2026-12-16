/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnarySubtract

/-!
# Loading a junction index and its cyclic predecessor

The junction loop's completed count is one-based. Copy and decrement it to get the index.
Only the first position wraps: use the ring size instead of the zero index before decrementing
the predecessor. The loop and source counts themselves are restored exactly.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- The predecessor's numeric formula also covers the saturated empty-count case.
def costPredecessor (m i : ℕ) : ℕ := if i = 0 then m - 1 else i - 1

-- Read the loaded position without consuming it, and put the predecessor into slot 16.
noncomputable def loadCostPredecessor (l : Fin 19 ↪ K) : Program K Unit :=
  bind (empty (l 15)) fun first =>
    bind (copy (if first then l 14 else l 15) (l 16) (l 7)) (fun _ => decrementUnary (l 16))

-- A successful predecessor calculation preserves its operands and empty scratch.
theorem loadCostPredecessor_run (l : Fin 19 ↪ K) (S : Store K) (m i N : ℕ)
    (hm : m ≤ N) (hi : i ≤ N) (h₁₄ : S (l 14) = cnt true m)
    (h₁₅ : S (l 15) = cnt true i) (h₁₆ : S (l 16) = []) (h₇ : S (l 7) = []) :
    Works (loadCostPredecessor l) (2 * N + 5) S
      (some ((), update S (l 16) (cnt true (costPredecessor m i)))) := by
  let f := decide (i = 0)
  let n := if i = 0 then m else i
  let k := if f then l 14 else l 15
  let A := update S (l 16) (cnt true n)
  have ne {a b : Fin 19} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  have hk₁ : k ≠ l 16 := by
    dsimp only [k]
    split <;> exact ne (by decide)
  have hk₂ : k ≠ l 7 := by
    dsimp only [k]
    split <;> exact ne (by decide)
  have hk : S k = cnt true n := by
    by_cases h : i = 0 <;> simp [k, f, n, h, h₁₄, h₁₅]
  have hEmpty := empty_run (l 15) S
  have hFirst : (cnt true i).isEmpty = f := by cases i <;> rfl
  rw [h₁₅, hFirst] at hEmpty
  have hCopy := addUnary_run k (l 16) (l 7) hk₁ hk₂ (ne (by decide)) S n 0 hk h₁₆ h₇
  rw [Nat.add_zero] at hCopy
  have hDec := decrementUnary_run (l 16) A n (update_self _ _ _)
  have hPrev : n - 1 = costPredecessor m i := by
    by_cases h : i = 0 <;> simp [n, costPredecessor, h]
  simp only [A, update_idem, hPrev] at hDec
  let next (first : Bool) : Program K Unit :=
    bind (copy (if first then l 14 else l 15) (l 16) (l 7)) (fun _ => decrementUnary (l 16))
  have hNext : Works (next f) _ S
      (some ((), update S (l 16) (cnt true (costPredecessor m i)))) :=
    bind_some (q := fun _ => decrementUnary (l 16)) hCopy hDec
  have hRun := bind_some (q := next) hEmpty hNext
  have hn : n ≤ N := by dsimp only [n]; split <;> assumption
  exact hRun.mono (by omega)

-- Convert the one-based completed count at slot 18 to the two zero-based lengths.
noncomputable def loadCostPosition (l : Fin 19 ↪ K) : Program K Unit :=
  bind (copy (l 18) (l 15) (l 7)) fun _ =>
    bind (decrementUnary (l 15)) (fun _ => loadCostPredecessor l)

-- The ready state holds the exact index and predecessor, with both destinations newly loaded.
theorem loadCostPosition_run (l : Fin 19 ↪ K) (S : Store K) (m i N : ℕ)
    (hm : m ≤ N) (hi : i ≤ N) (h₁₄ : S (l 14) = cnt true m)
    (h₁₈ : S (l 18) = cnt true (i + 1)) (h₁₅ : S (l 15) = [])
    (h₁₆ : S (l 16) = []) (h₇ : S (l 7) = []) :
    Works (loadCostPosition l) (4 * N + 11) S
      (some ((), setTwo S (l 15) (l 16) (cnt true i) (cnt true (costPredecessor m i)))) := by
  let A := update S (l 15) (cnt true (i + 1))
  let T := update S (l 15) (cnt true i)
  have ne {a b : Fin 19} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  have hCopy := addUnary_run (l 18) (l 15) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S (i + 1) 0 h₁₈ h₁₅ h₇
  rw [Nat.add_zero] at hCopy
  have hDec := decrementUnary_run (l 15) A (i + 1) (update_self _ _ _)
  simp only [A, update_idem, Nat.add_sub_cancel] at hDec
  have ht (j : Fin 19) (hj : j ≠ 15) : T (l j) = S (l j) := update_of_ne (ne hj) _ _
  have hPrev := loadCostPredecessor_run l T m i N hm hi ((ht 14 (by decide)).trans h₁₄)
    (update_self _ _ _) ((ht 16 (by decide)).trans h₁₆) ((ht 7 (by decide)).trans h₇)
  have hRun := bind_some (q := fun _ =>
    bind (decrementUnary (l 15)) (fun _ => loadCostPredecessor l))
    hCopy (bind_some (q := fun _ => loadCostPredecessor l) hDec hPrev)
  exact hRun.mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
