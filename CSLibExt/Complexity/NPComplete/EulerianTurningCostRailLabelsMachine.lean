/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEdgeRowMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnarySubtract

/-!
# Computing the endpoint labels of the three rails at a junction

The ring traversal has a unary position counter and a read-only vertex offset. A join at
position `i` has endpoints `offset + i` and `offset + (i + 1)`, except at the final junction,
where the second endpoint is `offset`. The last position is detected by the loop counter.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Map endpoint slots onto 3 and 4, keep slot 5 for arithmetic, and use 6–10 for row output. -/
def ringEdgeRowIndices : Fin 7 ↪ Fin 11 where
  toFun i := if i.val < 2 then ⟨i.val + 3, by have := i.isLt; omega⟩
    else ⟨i.val + 4, by have := i.isLt; omega⟩
  inj' := by decide

/-- Load the outgoing endpoint by adding the read-only offset to the traversal position. -/
noncomputable def railLeftLabel (l : Fin 11 ↪ K) : Program K Unit :=
  bind (copy (l 2) (l 3) (l 5)) fun _ =>
    bind (copy (l 1) (l 3) (l 5)) fun _ => decrementUnary (l 3)

/-- On the final iteration, the successor returns to the offset; otherwise read `i + 1`. -/
noncomputable def railRightLabel (l : Fin 11 ↪ K) : Program K Unit :=
  bind (copy (l 2) (l 4) (l 5)) fun _ =>
    bind (empty (l 0)) fun last =>
      if last then pure () else copy (l 1) (l 4) (l 5)

/-- Load both endpoint labels using only generated unary counts. -/
noncomputable def railLabels (l : Fin 11 ↪ K) : Program K Unit :=
  bind (railLeftLabel l) (fun _ => railRightLabel l)

omit [DecidableEq K] in
private theorem reg_ne {i j : Fin 11} (l : Fin 11 ↪ K) (h : i ≠ j) : l i ≠ l j :=
  fun e => h (l.injective e)

/-- A linear actual machine run loads the outgoing label, without changing the iterators. -/
theorem railLeftLabel_run (l : Fin 11 ↪ K) (S : Store K) (b i : ℕ)
    (hs : S (l 1) = cnt true (i + 1)) (hb : S (l 2) = cnt true b)
    (h₃ : S (l 3) = []) (h₅ : S (l 5) = []) :
    Works (railLeftLabel l) (2 * b + 2 * i + 8) S
      (some ((), update S (l 3) (cnt true (b + i)))) := by
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := reg_ne l h
  let T := update S (l 3) (cnt true b)
  let U := update S (l 3) (cnt true ((i + 1) + b))
  have h₁ := addUnary_run (l 2) (l 3) (l 5) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S b 0 hb h₃ h₅
  rw [Nat.add_zero] at h₁
  have hT1 : T (l 1) = cnt true (i + 1) := (update_of_ne (ne (by decide)) _ _).trans hs
  have hT3 : T (l 3) = cnt true b := update_self _ _ _
  have hT5 : T (l 5) = [] := (update_of_ne (ne (by decide)) _ _).trans h₅
  have h₂ : Works (copy (l 1) (l 3) (l 5)) (2 * (i + 1) + 2) T (some ((), U)) := by
    simpa only [T, U, update_idem] using addUnary_run (l 1) (l 3) (l 5) (ne (by decide))
      (ne (by decide)) (ne (by decide)) T (i + 1) b hT1 hT3 hT5
  have h₃ := decrementUnary_run (l 3) U ((i + 1) + b) (update_self _ _ _)
  have he : (i + 1) + b - 1 = b + i := by omega
  have hLast : Works (decrementUnary (l 3)) 2 U
      (some ((), update S (l 3) (cnt true (b + i)))) := by
    simpa only [U, update_idem, he] using h₃
  have hTail := bind_some (q := fun _ => decrementUnary (l 3)) h₂ hLast
  have h := bind_some (q := fun _ => bind (copy (l 1) (l 3) (l 5))
    (fun _ => decrementUnary (l 3))) h₁ hTail
  exact h.mono (by omega)

/-- Computing the successor label uses the real counter emptiness check, including wraparound. -/
theorem railRightLabel_run (l : Fin 11 ↪ K) (S : Store K) (b i remaining : ℕ)
    (hrem : S (l 0) = cnt true remaining) (hs : S (l 1) = cnt true (i + 1))
    (hb : S (l 2) = cnt true b) (h₄ : S (l 4) = []) (h₅ : S (l 5) = []) :
    Works (railRightLabel l) (2 * b + 2 * i + 7) S
      (some ((), update S (l 4) (cnt true (b + (if remaining = 0 then 0 else i + 1))))) := by
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := reg_ne l h
  let T := update S (l 4) (cnt true b)
  have h₁ := addUnary_run (l 2) (l 4) (l 5) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S b 0 hb h₄ h₅
  rw [Nat.add_zero] at h₁
  have hT0 : T (l 0) = cnt true remaining := (update_of_ne (ne (by decide)) _ _).trans hrem
  have hT1 : T (l 1) = cnt true (i + 1) := (update_of_ne (ne (by decide)) _ _).trans hs
  have hT4 : T (l 4) = cnt true b := update_self _ _ _
  have hT5 : T (l 5) = [] := (update_of_ne (ne (by decide)) _ _).trans h₅
  let next (last : Bool) : Program K Unit := if last then pure () else copy (l 1) (l 4) (l 5)
  have hE := empty_run (l 0) T
  change Works (empty (l 0)) 1 T (some ((T (l 0)).isEmpty, T)) at hE
  rw [hT0] at hE
  have hCase : Works (bind (empty (l 0)) next) (2 * i + 5) T
      (some ((), update S (l 4) (cnt true (b + (if remaining = 0 then 0 else i + 1))))) := by
    cases remaining with
    | zero =>
      have hEmpty : Works (empty (l 0)) 1 T (some (true, T)) := hE
      have hNext : Works (next true) 1 T (some ((), T)) := pure_run () T
      simpa only [ite_true, Nat.add_zero] using (bind_some (q := next) hEmpty hNext).mono
        (show 1 + 1 ≤ 2 * i + 5 by omega)
    | succ r =>
      have hEmpty : Works (empty (l 0)) 1 T (some (false, T)) := hE
      have hNext : Works (next false) (2 * (i + 1) + 2) T
          (some ((), update S (l 4) (cnt true (b + (i + 1))))) := by
        change Works (copy (l 1) (l 4) (l 5)) _ _ _
        simpa only [T, update_idem, Nat.add_comm (i + 1) b] using
          addUnary_run (l 1) (l 4) (l 5) (ne (by decide)) (ne (by decide)) (ne (by decide))
            T (i + 1) b hT1 hT4 hT5
      simpa only [Nat.succ_ne_zero, ite_false] using (bind_some (q := next) hEmpty hNext).mono
        (show 1 + (2 * (i + 1) + 2) ≤ 2 * i + 5 by omega)
  have h := bind_some (q := fun _ => bind (empty (l 0)) next) h₁ hCase
  exact h.mono (by omega)

/-- Both endpoint labels are loaded exactly; the loop counters and arithmetic scratch are kept. -/
theorem railLabels_run (l : Fin 11 ↪ K) (S : Store K) (b i rem : ℕ)
    (hr : S (l 0) = cnt true rem) (hi : S (l 1) = cnt true (i + 1)) (hb : S (l 2) = cnt true b)
    (h₃ : S (l 3) = []) (h₄ : S (l 4) = []) (h₅ : S (l 5) = []) :
    Works (railLabels l) (4 * b + 4 * i + 15) S
      (some ((), setTwo S (l 3) (l 4) (cnt true (b + i))
        (cnt true (b + (if rem = 0 then 0 else i + 1))))) := by
  let T := update S (l 3) (cnt true (b + i))
  have ht (j : Fin 11) (hj : j ≠ 3) : T (l j) = S (l j) :=
    update_of_ne (reg_ne l hj) _ _
  have hL := railLeftLabel_run l S b i hi hb h₃ h₅
  have hR := railRightLabel_run l T b i rem ((ht 0 (by decide)).trans hr)
    ((ht 1 (by decide)).trans hi) ((ht 2 (by decide)).trans hb)
    ((ht 4 (by decide)).trans h₄) ((ht 5 (by decide)).trans h₅)
  exact (bind_some (q := fun _ => railRightLabel l) hL hR).mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
