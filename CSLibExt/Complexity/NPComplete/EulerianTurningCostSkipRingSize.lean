/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingListMachine
import CSLibExt.Computability.CookLevin

/-!
# Skipping one earlier ring in a vertex-offset lookup

For a later variable, add the sizes of all preceding vertex blocks. Each skipped size frame
contains a unary junction count. The operation takes the exact next frame, advances the base by
three times that count, and resets the size register for the next frame.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Read one size, advance the vertex base, and clear the size register. -/
noncomputable def skipRingSize (l : Fin 5 ↪ K) : Program K Unit :=
  bind (splitFrame (l 0) (l 1) (l 2)) fun _ =>
    bind (scaleAddUnary (l 1) (l 3) (l 4) 3) (fun _ => clear (l 1))

/-- The exact effect of skipping the next ring, with an actual step bound that includes the
original table scan bound and the loaded unary count. -/
theorem skipRingSize_run (l : Fin 5 ↪ K) (S : Store K) (b m : ℕ) (ms : List ℕ)
    (h₀ : S (l 0) = ringCountsWord (m :: ms)) (h₁ : S (l 1) = []) (h₂ : S (l 2) = [])
    (h₃ : S (l 3) = cnt true b) (h₄ : S (l 4) = []) :
    Works (skipRingSize l) ((S (l 0)).length + 7 * m + 10) S
      (some ((), setTwo S (l 0) (l 3) (ringCountsWord ms) (cnt true (b + 3 * m)))) := by
  let T := setTwo S (l 0) (l 1) (ringCountsWord ms) (cnt true m)
  let U := update T (l 3) (cnt true (3 * m + b))
  have ne {i j : Fin 5} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hRead := splitFrame_run (l 0) (l 1) (l 2) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S h₂
  have hs : undelimit (S (l 0)) = some (cnt true m, ringCountsWord ms) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr h₀
  have hSplit : Works (splitFrame (l 0) (l 1) (l 2)) ((S (l 0)).length + 2)
      S (some ((), T)) := by
    simpa only [hs, Option.map_some, h₁, List.append_nil] using hRead
  have ht₁ : T (l 1) = cnt true m := update_self _ _ _
  have ht₃ : T (l 3) = cnt true b := by simp [T, setTwo, h₃]
  have ht₄ : T (l 4) = [] := by simp [T, setTwo, h₄]
  have hAdd := scaleAddUnary_run (l 1) (l 3) (l 4) (ne (by decide)) (ne (by decide))
    (ne (by decide)) 3 T m b ht₁ ht₃ ht₄
  have hU₁ : U (l 1) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans ht₁
  have hClear := clear_run (l 1) U
  have hUlen : (U (l 1)).length = m := by simp [hU₁, cnt]
  have hOut : update U (l 1) [] =
      setTwo S (l 0) (l 3) (ringCountsWord ms) (cnt true (b + 3 * m)) := by
    funext k
    by_cases h1 : k = l 1
    · subst k; simp [setTwo, h₁]
    by_cases h3 : k = l 3
    · subst k; simp [U, setTwo, Nat.add_comm b]
    simp only [U, T, setTwo, update_of_ne h1, update_of_ne h3]
  rw [hUlen, hOut] at hClear
  have hTail := bind_some (q := fun _ => clear (l 1)) hAdd hClear
  have h := bind_some (q := fun _ => bind (scaleAddUnary (l 1) (l 3) (l 4) 3)
    (fun _ => clear (l 1))) hSplit hTail
  exact h.mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
