/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailLabelsMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryScale

/-!
# Computing a ring's terminal endpoint labels

At junction `i` in a ring of size `m`, its first terminal is numbered `base + m + 2*i`.
The loop keeps `remaining = m - 1 - i` and `done = i + 1`. The label calculation uses
`remaining + 3*done - 2 = m + 2*i`, so only count copies and two decrements are needed.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Compute the first terminal's dense label in the right-endpoint register. -/
noncomputable def terminalRightLabel (l : Fin 11 ↪ K) : Program K Unit :=
  bind (copy (l 2) (l 4) (l 5)) fun _ =>
    bind (copy (l 0) (l 4) (l 5)) fun _ =>
      bind (scaleAddUnary (l 1) (l 4) (l 5) 3) fun _ =>
        bind (decrementUnary (l 4)) (fun _ => decrementUnary (l 4))

/-- Load the junction and its first terminal as a pair of unary vertex numbers. -/
noncomputable def terminalLabels (l : Fin 11 ↪ K) : Program K Unit :=
  bind (railLeftLabel l) (fun _ => terminalRightLabel l)

omit [DecidableEq K] in
private theorem reg_ne {i j : Fin 11} (l : Fin 11 ↪ K) (h : i ≠ j) : l i ≠ l j :=
  fun e => h (l.injective e)

/-- The terminal label calculation changes only its destination and charges the actual copies. -/
theorem terminalRightLabel_run (l : Fin 11 ↪ K) (S : Store K) (b i remaining : ℕ)
    (h₀ : S (l 0) = cnt true remaining) (h₁ : S (l 1) = cnt true (i + 1))
    (h₂ : S (l 2) = cnt true b) (h₄ : S (l 4) = []) (h₅ : S (l 5) = []) :
    Works (terminalRightLabel l) (2 * b + 2 * remaining + 6 * i + 21) S
      (some ((), update S (l 4) (cnt true (b + remaining + 3 * i + 1)))) := by
  have ne {a c : Fin 11} (h : a ≠ c) : l a ≠ l c := reg_ne l h
  let T := update S (l 4) (cnt true b)
  let U := update S (l 4) (cnt true (remaining + b))
  let m := 3 * (i + 1) + (remaining + b)
  let V := update S (l 4) (cnt true m)
  let W := update S (l 4) (cnt true (m - 1))
  have hFirst := addUnary_run (l 2) (l 4) (l 5) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S b 0 h₂ h₄ h₅
  rw [Nat.add_zero] at hFirst
  have hT0 : T (l 0) = cnt true remaining := (update_of_ne (ne (by decide)) _ _).trans h₀
  have hT4 : T (l 4) = cnt true b := update_self _ _ _
  have hT5 : T (l 5) = [] := (update_of_ne (ne (by decide)) _ _).trans h₅
  have hSecond : Works (copy (l 0) (l 4) (l 5)) (2 * remaining + 2) T (some ((), U)) := by
    simpa only [T, U, update_idem] using addUnary_run (l 0) (l 4) (l 5) (ne (by decide))
      (ne (by decide)) (ne (by decide)) T remaining b hT0 hT4 hT5
  have hU1 : U (l 1) = cnt true (i + 1) := (update_of_ne (ne (by decide)) _ _).trans h₁
  have hU4 : U (l 4) = cnt true (remaining + b) := update_self _ _ _
  have hU5 : U (l 5) = [] := (update_of_ne (ne (by decide)) _ _).trans h₅
  have hThird : Works (scaleAddUnary (l 1) (l 4) (l 5) 3) (3 * (2 * (i + 1) + 2) + 1) U
      (some ((), V)) := by
    simpa only [U, V, m, update_idem] using scaleAddUnary_run (l 1) (l 4) (l 5) (ne (by decide))
      (ne (by decide)) (ne (by decide)) 3 U (i + 1) (remaining + b) hU1 hU4 hU5
  have hDec1 : Works (decrementUnary (l 4)) 2 V (some ((), W)) := by
    simpa only [V, W, update_idem] using decrementUnary_run (l 4) V m (update_self _ _ _)
  have hValue : m - 1 - 1 = b + remaining + 3 * i + 1 := by dsimp only [m]; omega
  have hDec2 : Works (decrementUnary (l 4)) 2 W
      (some ((), update S (l 4) (cnt true (b + remaining + 3 * i + 1)))) := by
    simpa only [W, update_idem, hValue] using
      decrementUnary_run (l 4) W (m - 1) (update_self _ _ _)
  have hTail := bind_some (q := fun _ => decrementUnary (l 4)) hDec1 hDec2
  have hScale := bind_some (q := fun _ => bind (decrementUnary (l 4))
    (fun _ => decrementUnary (l 4))) hThird hTail
  have hRest := bind_some (q := fun _ => bind (scaleAddUnary (l 1) (l 4) (l 5) 3) fun _ =>
    bind (decrementUnary (l 4)) (fun _ => decrementUnary (l 4))) hSecond hScale
  have h := bind_some (q := fun _ => bind (copy (l 0) (l 4) (l 5)) fun _ =>
    bind (scaleAddUnary (l 1) (l 4) (l 5) 3) fun _ =>
      bind (decrementUnary (l 4)) (fun _ => decrementUnary (l 4))) hFirst hRest
  exact h.mono (by omega)

/-- Load both labels without modifying the counters or the row accumulator. -/
theorem terminalLabels_run (l : Fin 11 ↪ K) (S : Store K) (b i remaining : ℕ)
    (h₀ : S (l 0) = cnt true remaining) (h₁ : S (l 1) = cnt true (i + 1))
    (h₂ : S (l 2) = cnt true b) (h₃ : S (l 3) = []) (h₄ : S (l 4) = []) (h₅ : S (l 5) = []) :
    Works (terminalLabels l) (4 * b + 2 * remaining + 8 * i + 29) S
      (some ((), setTwo S (l 3) (l 4) (cnt true (b + i))
        (cnt true (b + remaining + 3 * i + 1)))) := by
  let T := update S (l 3) (cnt true (b + i))
  have eq (j : Fin 11) (hj : j ≠ 3) : T (l j) = S (l j) := update_of_ne (reg_ne l hj) _ _
  have hL := railLeftLabel_run l S b i h₁ h₂ h₃ h₅
  have hR := terminalRightLabel_run l T b i remaining ((eq 0 (by decide)).trans h₀)
    ((eq 1 (by decide)).trans h₁) ((eq 2 (by decide)).trans h₂)
    ((eq 4 (by decide)).trans h₄) ((eq 5 (by decide)).trans h₅)
  exact (bind_some (q := fun _ => terminalRightLabel l) hL hR).mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
