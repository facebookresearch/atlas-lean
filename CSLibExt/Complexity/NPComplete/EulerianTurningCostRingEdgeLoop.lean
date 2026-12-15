/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTerminalJoinMachine

/-!
# Emitting a complete variable ring's edge rows

The canonical order prints all of the ring's parallel rails, followed by its terminal edges.
The same bounded position counter is restored between these two passes. Both stages take time
polynomial in the ring's generated numeric labels and its junction count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The ring's terminal rows in junction order and false-then-true terminal order. -/
def ringTerminalRows (b m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => terminalRowsAt b i (m - 1 - i)

/-- Emit a terminal edge block using the same ring size and base-vertex registers as the rails. -/
noncomputable def emitRingTerminals (l : Fin 11 ↪ K) : Program K Unit :=
  forUnary (l 0) (l 1) (emitTerminalJoin l)

private theorem encodeEdgeRows_flatMap (f : ℕ → List (ℕ × ℕ)) (is : List ℕ) :
    bitEncode (is.flatMap f) = is.flatMap (fun i => bitEncode (f i)) := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, List.flatMap_cons, encodeEdgeRows_append, ih]

/-- Every terminal edge is emitted in canonical order, with bounded actual execution. -/
theorem emitRingTerminals_run (l : Fin 11 ↪ K) (S : Store K) (b m N : ℕ) (hN : b + 3 * m ≤ N)
    (h₀ : S (l 0) = cnt true m) (h₁ : S (l 1) = []) (h₂ : S (l 2) = cnt true b)
    (he : RailWorkspace l S) :
    Works (emitRingTerminals l)
      (m * (2 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 10 * N + 34) + m + 2)
      S (some ((), update S (l 10) ((bitEncode (ringTerminalRows b m)).reverse ++ S (l 10)))) := by
  let frag (i : ℕ) := bitEncode (terminalRowsAt b i (m - 1 - i))
  let B := 2 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 10 * N + 33
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hBody (i : ℕ) (hi : i < m) (T : Store K) (ht₀ : T (l 0) = cnt true (m - 1 - i))
      (ht₁ : T (l 1) = cnt true (i + 1))
      (hT : ∀ k, k ≠ l 0 → k ≠ l 1 → k ≠ l 10 → T k = S k) :
      Works (emitTerminalJoin l) B T
        (some ((), update T (l 10) ((frag i).reverse ++ T (l 10)))) := by
    have hOb := hT (l 2) (ne (by decide)) (ne (by decide)) (ne (by decide))
    have hScratch : RailWorkspace l T := by
      intro j hj hj'
      have hNe (k : Fin 11) (hk : k.val < 3 ∨ 10 ≤ k.val) : j ≠ k := by
        intro h
        have hh := congrArg Fin.val h
        omega
      rw [hT _ (ne (hNe 0 (by decide))) (ne (hNe 1 (by decide))) (ne (hNe 10 (by decide)))]
      exact he j hj hj'
    exact emitTerminalJoin_run l T b i (m - 1 - i) N (by omega) ht₀ ht₁ (hOb.trans h₂) hScratch
  have hr := forUnary_emit_run (l 0) (l 1) (l 10) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (emitTerminalJoin l) m B S h₀ h₁ frag hBody
  have hh : unaryLoopWord frag m = bitEncode (ringTerminalRows b m) :=
    (encodeEdgeRows_flatMap _ (List.range m)).symm
  rw [hh] at hr
  exact hr

/-- Both edge blocks of a ring, in the numbering's exact order. -/
def ringRows (b m : ℕ) : List (ℕ × ℕ) := ringRailRows b m ++ ringTerminalRows b m

/-- Emit the complete edge block for one variable's ring. -/
noncomputable def emitRingEdges (l : Fin 11 ↪ K) : Program K Unit :=
  bind (emitRingRails l) (fun _ => emitRingTerminals l)

/-- The exact two-pass ring emitter, including clearing the endpoint rows after each join. -/
theorem emitRingEdges_run (l : Fin 11 ↪ K) (S : Store K) (b m N : ℕ) (hN : b + 3 * m ≤ N)
    (h₀ : S (l 0) = cnt true m) (h₁ : S (l 1) = []) (h₂ : S (l 2) = cnt true b)
    (he : RailWorkspace l S) :
    Works (emitRingEdges l)
      ((m * (3 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 6 * N + 19) + m + 2) +
        (m * (2 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 10 * N + 34) + m + 2))
      S (some ((), update S (l 10) ((bitEncode (ringRows b m)).reverse ++ S (l 10)))) := by
  let T := update S (l 10) ((bitEncode (ringRailRows b m)).reverse ++ S (l 10))
  have ne {j k : Fin 11} (h : j ≠ k) : l j ≠ l k := fun e => h (l.injective e)
  have hRail := emitRingRails_run l S b m N (by omega) h₀ h₁ h₂ he
  have hT (j : Fin 11) (hj : j ≠ 10) : T (l j) = S (l j) := update_of_ne (ne hj) _ _
  have hTerm := emitRingTerminals_run l T b m N hN ((hT 0 (by decide)).trans h₀)
    ((hT 1 (by decide)).trans h₁) ((hT 2 (by decide)).trans h₂) (fun i hi hj =>
      (hT i (fun hk => by have hh := congrArg Fin.val hk; omega)).trans (he i hi hj))
  have hT10 : T (l 10) = (bitEncode (ringRailRows b m)).reverse ++ S (l 10) := update_self _ _ _
  have hout : update T (l 10) ((bitEncode (ringTerminalRows b m)).reverse ++ T (l 10)) =
      update S (l 10) ((bitEncode (ringRows b m)).reverse ++ S (l 10)) := by
    rw [hT10]
    simp only [T, update_idem, ringRows, encodeEdgeRows_append, List.reverse_append,
      List.append_assoc]
  rw [hout] at hTerm
  exact bind_some (q := fun _ => emitRingTerminals l) hRail hTerm

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
