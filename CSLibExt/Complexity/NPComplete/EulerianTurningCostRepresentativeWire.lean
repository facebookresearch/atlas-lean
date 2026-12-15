/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackUnaryLoop

/-!
# Selecting the representative of a wire at a switch

Only the second switched position is mapped to a different wire. On unary wire indices, a
complete word comparison decides that branch, after which the selected index is copied exactly.
The incoming words and all scratch registers are preserved.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The switch merges wire `b` into its representative `a`. -/
def representativeWire (a b w : ℕ) : ℕ := if w = b then a else w

/-- Compare the query in slot 2 with the removed wire in 1, writing the representative into 3. -/
noncomputable def representativeWireProgram (l : Fin 7 ↪ K) : Program K Unit :=
  bind (equalWord (l 2) (l 1) (l 4) (l 5)) fun hit =>
    copy (if hit then l 0 else l 2) (l 3) (l 6)

/-- The representative calculation is linear in the generated unary wire lengths. -/
theorem representativeWireProgram_run (l : Fin 7 ↪ K) (S : Store K) (a b w N : ℕ)
    (ha : a ≤ N) (hw : w ≤ N) (h₀ : S (l 0) = cnt true a) (h₁ : S (l 1) = cnt true b)
    (h₂ : S (l 2) = cnt true w) (he : ∀ i : Fin 7, 3 ≤ i.val → S (l i) = []) :
    Works (representativeWireProgram l) (5 * N + 5) S
      (some ((), update S (l 3) (cnt true (representativeWire a b w)))) := by
  have ne {i j : Fin 7} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hd : Distinct4 (l 2) (l 1) (l 4) (l 5) :=
    ⟨ne (by decide), ne (by decide), ne (by decide), ne (by decide), ne (by decide), ne (by decide)⟩
  have hc := equalWord_run _ _ _ _ hd S (he 4 (by decide)) (he 5 (by decide))
  have hl : (S (l 2)).length = w := by simp [h₂, cnt]
  rw [hl] at hc
  let next (hit : Bool) : Program K Unit := copy (if hit then l 0 else l 2) (l 3) (l 6)
  by_cases h : w = b
  · have hs : S (l 2) = S (l 1) := by rw [h₂, h₁, h]
    have hC : Works (equalWord (l 2) (l 1) (l 4) (l 5)) (3 * w + 3) S (some (true, S)) := by
      simpa [hs] using hc
    have hCopy : Works (next true) (2 * a + 2) S (some ((), update S (l 3) (cnt true a))) := by
      change Works (copy (l 0) (l 3) (l 6)) _ _ _
      simpa only [Nat.add_zero] using addUnary_run (l 0) (l 3) (l 6) (ne (by decide))
        (ne (by decide)) (ne (by decide)) S a 0 h₀ (he 3 (by decide)) (he 6 (by decide))
    rw [representativeWire, ite_eq_left h]
    exact (bind_some (q := next) hC hCopy).mono (by omega)
  · have hs : S (l 2) ≠ S (l 1) := by
      intro e
      have H := congrArg List.length e
      exact h (by simpa only [h₂, h₁, cnt, List.length_replicate] using H)
    have hC : Works (equalWord (l 2) (l 1) (l 4) (l 5)) (3 * w + 3) S (some (false, S)) := by
      simpa [hs] using hc
    have hCopy : Works (next false) (2 * w + 2) S (some ((), update S (l 3) (cnt true w))) := by
      change Works (copy (l 2) (l 3) (l 6)) _ _ _
      simpa only [Nat.add_zero] using addUnary_run (l 2) (l 3) (l 6) (ne (by decide))
        (ne (by decide)) (ne (by decide)) S w 0 h₂ (he 3 (by decide)) (he 6 (by decide))
    rw [representativeWire, ite_eq_right h]
    exact (bind_some (q := next) hC hCopy).mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
