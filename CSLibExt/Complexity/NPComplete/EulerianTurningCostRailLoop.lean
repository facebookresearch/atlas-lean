/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailJoinMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryEmitLoop

/-!
# Traversing all rail joins of a variable ring

Use one bounded unary pass over the junctions. The last join returns to the first junction.
The row count is exactly three per junction, and the required input counts are determined by
occurrence counts and the previously assigned vertex offset.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/- A ring's ordered rail rows, in increasing junction position and increasing rail index. -/
def ringRailRows (b m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => railRowsAt b i (m - 1 - i)

/- Canonical list encoding preserves append as word concatenation. -/
theorem encodeEdgeRows_append (as bs : List (ℕ × ℕ)) :
    bitEncode (as ++ bs) = bitEncode as ++ bitEncode bs := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change delimit (bitEncode a) ++ bitEncode (as ++ bs) =
      (delimit (bitEncode a) ++ bitEncode as) ++ bitEncode bs
    rw [ih, List.append_assoc]

/- **Encoding concatenated edge-row lists concatenates their encodings.**
For a list of natural-number indices, encoding the concatenated lists of endpoint pairs
is the same as concatenating the encoded list for each index in order.

Source: derived here. -/
theorem encodeEdgeRows_flatMap (f : ℕ → List (ℕ × ℕ)) (is : List ℕ) :
    bitEncode (is.flatMap f) = is.flatMap (fun i => bitEncode (f i)) := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, List.flatMap_cons, encodeEdgeRows_append, ih]

/- Emit the rail block of one ring, preserving the ring size and offset in unary. -/
noncomputable def emitRingRails (l : Fin 11 ↪ K) : Program K Unit :=
  forUnary (l 0) (l 1) (emitRailJoin l)

/- The full ordered rail block is emitted by the actual bounded machine. The step count is in
`m` and in an upper bound on the dense labels, not in the raw input variable name. -/
theorem emitRingRails_run (l : Fin 11 ↪ K) (S : Store K) (b m N : ℕ) (hN : b + m ≤ N)
    (h₀ : S (l 0) = cnt true m) (h₁ : S (l 1) = []) (h₂ : S (l 2) = cnt true b)
    (he : RailWorkspace l S) :
    Works (emitRingRails l)
      (m * (3 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 6 * N + 19) + m + 2)
      S (some ((), update S (l 10) ((bitEncode (ringRailRows b m)).reverse ++ S (l 10)))) := by
  let frag (i : ℕ) := bitEncode (railRowsAt b i (m - 1 - i))
  let B := 3 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 6 * N + 18
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hBody (i : ℕ) (hi : i < m) (T : Store K) (ht₀ : T (l 0) = cnt true (m - 1 - i))
      (ht₁ : T (l 1) = cnt true (i + 1))
      (hT : ∀ k, k ≠ l 0 → k ≠ l 1 → k ≠ l 10 → T k = S k) :
      Works (emitRailJoin l) B T (some ((), update T (l 10) ((frag i).reverse ++ T (l 10)))) := by
    have hOb := hT (l 2) (ne (by decide)) (ne (by decide)) (ne (by decide))
    have hScratch : RailWorkspace l T := by
      intro j hj hj'
      have hNe (k : Fin 11) (hk : k.val < 3 ∨ 10 ≤ k.val) : j ≠ k := by
        intro h
        have hh := congrArg Fin.val h
        omega
      rw [hT _ (ne (hNe 0 (by decide))) (ne (hNe 1 (by decide))) (ne (hNe 10 (by decide)))]
      exact he j hj hj'
    exact emitRailJoin_run l T b i (m - 1 - i) N (by omega) ht₀ ht₁ (hOb.trans h₂) hScratch
  have hr := forUnary_emit_run (l 0) (l 1) (l 10) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (emitRailJoin l) m B S h₀ h₁ frag hBody
  have hh : unaryLoopWord frag m = bitEncode (ringRailRows b m) :=
    (encodeEdgeRows_flatMap _ (List.range m)).symm
  rw [hh] at hr
  have hB : B + 1 = 3 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 6 * N + 19 := rfl
  rw [hB] at hr
  exact hr

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
