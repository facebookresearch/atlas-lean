/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEdgeRowMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackClearWords

/-!
# Appending one edge row and reclaiming its generated labels

The two labels may be temporary fields of a graph construction. Their values are encoded into
one canonical row with the verified writer, then the individual count words are cleared.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Print the edge and clear its two source label counts. -/
noncomputable def emitEdgeAndClear (l : Fin 7 ↪ K) : Program K Unit :=
  bind (emitEdgeRow l) (fun _ => clearWords [l 0, l 1])

/-- The actual row write and cleanup charges both unary words and produces one exact frame. -/
theorem emitEdgeAndClear_run (l : Fin 7 ↪ K) (S : Store K) (a b N : ℕ)
    (ha : a ≤ N) (hb : b ≤ N) (hₐ : S (l 0) = cnt true a) (hᵦ : S (l 1) = cnt true b)
    (he : ∀ i : Fin 4, S (edgeRowWork l i) = []) :
    Works (emitEdgeAndClear l) (2 * (N * (2 * N + 3) + 6 * N + 5) + a + b + 6) S
      (some ((), update (setTwo S (l 0) (l 1) [] []) (l 6)
        ((delimit (bitEncode (a, b))).reverse ++ S (l 6)))) := by
  let w := (delimit (bitEncode (a, b))).reverse ++ S (l 6)
  let T := update S (l 6) w
  have ne {i j : Fin 7} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hPrint := emitEdgeRow_run l S a b N ha hb hₐ hᵦ he
  have htₐ : T (l 0) = cnt true a := (update_of_ne (ne (by decide)) _ _).trans hₐ
  have htᵦ : T (l 1) = cnt true b := (update_of_ne (ne (by decide)) _ _).trans hᵦ
  have hClear := clearWords_run [l 0, l 1] T
  have hBound : clearWordsBound [l 0, l 1] T = a + b + 3 := by
    simp [clearWordsBound, htₐ, htᵦ, cnt]
    omega
  have hStore : clearWordsStore [l 0, l 1] T = update (setTwo S (l 0) (l 1) [] []) (l 6) w := by
    funext k
    by_cases h0 : k = l 0
    · subst k; simp [clearWordsStore, setTwo]
    by_cases h1 : k = l 1
    · subst k; simp [clearWordsStore, setTwo]
    by_cases h6 : k = l 6
    · subst k; simp [clearWordsStore, T, setTwo]
    simp [clearWordsStore, T, setTwo, h0, h1, h6]
  rw [hBound, hStore] at hClear
  have h := bind_some (q := fun _ => clearWords [l 0, l 1]) hPrint hClear
  exact h.mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
