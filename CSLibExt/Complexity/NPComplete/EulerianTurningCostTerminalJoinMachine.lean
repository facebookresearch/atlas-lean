/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostTerminalLabelsMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailLoop
import Mathlib.Tactic.FinCases

/-!
# Emitting the two terminal edges at each ring junction

Print the two ordered pairs with the same junction endpoint and consecutive terminal numbers.
Write the `false` terminal first. After resetting the endpoint registers the same machine can
be used in the next bounded junction iteration.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Print the edge twice with the second right endpoint one higher. -/
noncomputable def emitConsecutiveTerminalRows (l : Fin 7 ↪ K) : Program K Unit :=
  bind (emitEdgeRow l) fun _ =>
    bind (pushWord (l 1) [true]) (fun _ => emitEdgeRow l)

/-- Write two rows in the exact `false`, then `true` order. -/
theorem emitConsecutiveTerminalRows_run (l : Fin 7 ↪ K) (S : Store K) (a b N : ℕ)
    (ha : a ≤ N) (hb : b + 1 ≤ N) (hₐ : S (l 0) = cnt true a) (hᵦ : S (l 1) = cnt true b)
    (he : ∀ j : Fin 4, S (edgeRowWork l j) = []) :
    Works (emitConsecutiveTerminalRows l) (2 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 1) S
      (some ((), setTwo S (l 1) (l 6) (cnt true (b + 1))
        ((bitEncode ([(a, b), (a, b + 1)] : List (ℕ × ℕ))).reverse ++ S (l 6)))) := by
  let first := (delimit (bitEncode (a, b))).reverse
  let second := (delimit (bitEncode (a, b + 1))).reverse
  let T := update S (l 6) (first ++ S (l 6))
  let U := update T (l 1) (cnt true (b + 1))
  have d {i j : Fin 7} (h : i ≠ j) : l i ≠ l j := fun h' => h (l.injective h')
  have hFirst := emitEdgeRow_run l S a b N ha (by omega) hₐ hᵦ he
  have hT1 : T (l 1) = cnt true b := (update_of_ne (d (by decide)) _ _).trans hᵦ
  have hPush := pushWord_run (l 1) [true] T
  have hInc : [true] ++ T (l 1) = cnt true (b + 1) := by rw [hT1]; rfl
  rw [hInc] at hPush
  have hu0 : U (l 0) = cnt true a := (update_of_ne (d (by decide)) _ _).trans
    ((update_of_ne (d (by decide)) _ _).trans hₐ)
  have hu1 : U (l 1) = cnt true (b + 1) := update_self _ _ _
  have hw (j : Fin 4) : U (edgeRowWork l j) = [] := by
    have d1 : edgeRowWork l j ≠ l 1 := fun h => rowOutside l 1 (by decide) ⟨j, h⟩
    have d6 : edgeRowWork l j ≠ l 6 := fun h => rowOutside l 6 (by decide) ⟨j, h⟩
    simp only [U, T, update_of_ne d1, update_of_ne d6]
    exact he j
  have hSecond := emitEdgeRow_run l U a (b + 1) N ha hb hu0 hu1 hw
  have hu6 : U (l 6) = first ++ S (l 6) :=
    (update_of_ne (d (by decide)) _ _).trans (update_self _ _ _)
  have hWord : (bitEncode ([(a, b), (a, b + 1)] : List (ℕ × ℕ))).reverse = second ++ first := by
    change (delimit (bitEncode (a, b)) ++ (delimit (bitEncode (a, b + 1)) ++ [])).reverse = _
    simp only [List.append_nil, List.reverse_append, first, second]
  have hStore : update U (l 6) (second ++ U (l 6)) =
      setTwo S (l 1) (l 6) (cnt true (b + 1))
        ((bitEncode ([(a, b), (a, b + 1)] : List (ℕ × ℕ))).reverse ++ S (l 6)) := by
    rw [hu6, hWord, List.append_assoc]
    simp only [U, T, setTwo]
    rw [update_comm (d (show (6 : Fin 7) ≠ 1 by decide)), update_idem]
  change Works (emitEdgeRow l) _ U (some ((), update U (l 6) (second ++ U (l 6)))) at hSecond
  rw [hStore] at hSecond
  have hNext := bind_some (q := fun _ => emitEdgeRow l) hPush hSecond
  have h := bind_some (q := fun _ => bind (pushWord (l 1) [true]) (fun _ => emitEdgeRow l))
    hFirst hNext
  exact h.mono (by omega)

/-- The terminal rows at one junction, using the same counter layout as the rail emitter. -/
def terminalRowsAt (b i remaining : ℕ) : List (ℕ × ℕ) :=
  [(b + i, b + remaining + 3 * i + 1), (b + i, b + remaining + 3 * i + 1 + 1)]

/-- Print one junction's terminal rows and clear the two numeric temporaries. -/
noncomputable def emitTerminalJoin (l : Fin 11 ↪ K) : Program K Unit :=
  bind (terminalLabels l) fun _ =>
    bind (emitConsecutiveTerminalRows (ringEdgeRowIndices.trans l)) fun _ =>
      bind (clear (l 3)) fun _ => clear (l 4)

/-- The terminal-emission step writes exactly two rows and changes only the list accumulator. -/
theorem emitTerminalJoin_run (l : Fin 11 ↪ K) (S : Store K) (b i remaining N : ℕ)
    (hN : b + remaining + 3 * i + 2 ≤ N) (h₀ : S (l 0) = cnt true remaining)
    (h₁ : S (l 1) = cnt true (i + 1)) (h₂ : S (l 2) = cnt true b) (he : RailWorkspace l S) :
    Works (emitTerminalJoin l) (2 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 10 * N + 33)
      S (some ((), update S (l 10)
        ((bitEncode (terminalRowsAt b i remaining)).reverse ++ S (l 10)))) := by
  let a := b + i
  let r := b + remaining + 3 * i + 1
  let w := (bitEncode (terminalRowsAt b i remaining)).reverse ++ S (l 10)
  let U := setTwo S (l 3) (l 4) (cnt true a) (cnt true r)
  let T := setTwo U (l 4) (l 10) (cnt true (r + 1)) w
  let V := update T (l 3) []
  let el := ringEdgeRowIndices.trans l
  have ne {j k : Fin 11} (h : j ≠ k) : l j ≠ l k := fun e => h (l.injective e)
  have ha : a ≤ N := by dsimp only [a]; omega
  have hr : r + 1 ≤ N := by dsimp only [r]; omega
  have hload := terminalLabels_run l S b i remaining h₀ h₁ h₂ (he 3 (by decide) (by decide))
    (he 4 (by decide) (by decide)) (he 5 (by decide) (by decide))
  have hU₃ : U (el 0) = cnt true a := by
    change U (l 3) = _
    simp [U, setTwo, ne (show (3 : Fin 11) ≠ 4 by decide)]
  have hU₄ : U (el 1) = cnt true r := update_self _ _ _
  have hU₁₀ : U (el 6) = S (l 10) := by
    change U (l 10) = _
    simp [U, setTwo]
  have hWork (j : Fin 4) : U (edgeRowWork el j) = [] := by
    let k : Fin 11 := ⟨6 + j.val, by have := j.isLt; omega⟩
    have heq : edgeRowWork el j = l k := by fin_cases j <;> rfl
    rw [heq]
    have hnot (t : Fin 11) (ht : t.val < 6) : k ≠ t := by
      intro eq
      have h := congrArg Fin.val eq
      change 6 + j.val = t.val at h
      omega
    simp only [U, setTwo, update_of_ne (ne (hnot 3 (by decide))),
      update_of_ne (ne (hnot 4 (by decide)))]
    exact he k (by dsimp [k]; omega) (by have := j.isLt; dsimp [k]; omega)
  have hemit := emitConsecutiveTerminalRows_run el U a r N ha hr hU₃ hU₄ hWork
  change Works (emitConsecutiveTerminalRows el) _ U (some ((), setTwo U (l 4) (l 10)
    (cnt true (r + 1)) ((bitEncode (terminalRowsAt b i remaining)).reverse ++ U (el 6)))) at hemit
  rw [hU₁₀] at hemit
  have hClear₃ := clear_run (l 3) T
  have hClear₄ := clear_run (l 4) V
  have ht₃ : T (l 3) = cnt true a := by
    change setTwo U (l 4) (l 10) (cnt true (r + 1)) w (l 3) = _
    rw [setTwo, update_of_ne (ne (show (3 : Fin 11) ≠ 10 by decide)),
      update_of_ne (ne (show (3 : Fin 11) ≠ 4 by decide))]
    exact hU₃
  have hv₄ : V (l 4) = cnt true (r + 1) := by
    simp [V, T, setTwo]
  have hs₃ := congrArg List.length ht₃
  have hs₄ := congrArg List.length hv₄
  simp only [cnt, List.length_replicate] at hs₃ hs₄
  rw [hs₃] at hClear₃
  rw [hs₄] at hClear₄
  have hStore : update V (l 4) [] = update S (l 10) w := by
    funext k
    by_cases h3 : k = l 3
    · subst k; simp [V, T, he 3 (by decide) (by decide)]
    by_cases h4 : k = l 4
    · subst k; simp [he 4 (by decide) (by decide)]
    by_cases h10 : k = l 10
    · subst k; simp [V, T, setTwo]
    simp only [V, T, U, setTwo, update_of_ne h3, update_of_ne h4, update_of_ne h10]
  rw [hStore] at hClear₄
  have hClean := bind_some (q := fun _ => clear (l 4)) hClear₃ hClear₄
  have hWrite := bind_some (q := fun _ => bind (clear (l 3)) (fun _ => clear (l 4))) hemit hClean
  have h := bind_some (q := fun _ => bind (emitConsecutiveTerminalRows el)
    (fun _ => bind (clear (l 3)) (fun _ => clear (l 4)))) hload hWrite
  refine h.mono ?_
  dsimp only [a, r] at ha hr ⊢
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
