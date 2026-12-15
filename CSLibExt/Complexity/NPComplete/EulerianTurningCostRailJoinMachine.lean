/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailLabelsMachine
import Mathlib.Tactic.FinCases

/-!
# Emitting the ordered parallel rails at one junction

Each join contributes three separate edge rows with the same endpoints. The emitter writes
those rows at the end of the graph's edge-list prefix and then clears the generated endpoints
so the workspace can be reused for the next junction.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function Computability MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The per-position output of the ring traversal. A wrapping successor is at position zero. -/
def railRowsAt (b i remaining : ℕ) : List (ℕ × ℕ) :=
  List.replicate 3 (b + i, b + (if remaining = 0 then 0 else i + 1))

/-- Emit one complete three-edge join at the current ring position. -/
noncomputable def emitRailJoin (l : Fin 11 ↪ K) : Program K Unit :=
  bind (railLabels l) fun _ =>
    bind (repeatEdgeRow (ringEdgeRowIndices.trans l) 3) fun _ =>
      bind (clear (l 3)) fun _ => clear (l 4)

/-- Except for the endpoint-temporary registers and arithmetic scratch, the four row-printing
registers must be empty before starting a join. -/
def RailWorkspace (l : Fin 11 ↪ K) (S : Store K) : Prop :=
  ∀ i : Fin 11, 3 ≤ i.val → i.val < 10 → S (l i) = []

/-- Write the three rails with their exact endpoints in time polynomial in the generated vertex
label bound, preserving the traversal counters and restoring the work registers. -/
theorem emitRailJoin_run (l : Fin 11 ↪ K) (S : Store K) (b i remaining N : ℕ)
    (hb : b + i + 1 ≤ N) (h₀ : S (l 0) = cnt true remaining)
    (h₁ : S (l 1) = cnt true (i + 1)) (h₂ : S (l 2) = cnt true b) (he : RailWorkspace l S) :
    Works (emitRailJoin l) (3 * (2 * (N * (2 * N + 3) + 6 * N + 5) + 3) + 6 * N + 18)
      S (some ((), update S (l 10)
        ((bitEncode (railRowsAt b i remaining)).reverse ++ S (l 10)))) := by
  let a := b + i
  let r := b + (if remaining = 0 then 0 else i + 1)
  let w := (bitEncode (railRowsAt b i remaining)).reverse ++ S (l 10)
  let U := setTwo S (l 3) (l 4) (cnt true a) (cnt true r)
  let T := update U (l 10) w
  let V := update T (l 3) []
  let el := ringEdgeRowIndices.trans l
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hload := railLabels_run l S b i remaining h₀ h₁ h₂ (he 3 (by decide) (by decide))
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
    have hj : edgeRowWork el j = l k := by fin_cases j <;> rfl
    rw [hj]
    have h₃ : k ≠ 3 := fun e => by
      have hh := congrArg Fin.val e
      change 6 + j.val = 3 at hh
      omega
    have h₄ : k ≠ 4 := fun e => by
      have hh := congrArg Fin.val e
      change 6 + j.val = 4 at hh
      omega
    simp only [U, setTwo, update_of_ne (ne h₃), update_of_ne (ne h₄)]
    exact he k (by dsimp [k]; omega) (by have := j.isLt; dsimp [k]; omega)
  have ha : a ≤ N := by dsimp [a]; omega
  have hr : r ≤ N := by dsimp [r]; split <;> omega
  have hemit := repeatEdgeRow_run el 3 U a r N ha hr hU₃ hU₄ hWork
  change Works (repeatEdgeRow el 3) _ U
    (some ((), update U (l 10) ((bitEncode (railRowsAt b i remaining)).reverse ++ U (el 6))))
      at hemit
  rw [hU₁₀] at hemit
  have hClear₃ := clear_run (l 3) T
  have hClear₄ := clear_run (l 4) V
  have ht₃ : T (l 3) = cnt true a := (update_of_ne (ne (by decide)) _ _).trans hU₃
  have hv₄ : V (l 4) = cnt true r := by
    exact (update_of_ne (ne (by decide)) _ _).trans
      ((update_of_ne (ne (by decide)) _ _).trans hU₄)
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
    · subst k; simp [V, T]
    simp only [V, T, U, setTwo, update_of_ne h3, update_of_ne h4, update_of_ne h10]
  rw [hStore] at hClear₄
  have hClean := bind_some (q := fun _ => clear (l 4)) hClear₃ hClear₄
  have hEmit := bind_some (q := fun _ => bind (clear (l 3)) (fun _ => clear (l 4))) hemit hClean
  have h := bind_some (q := fun _ => bind (repeatEdgeRow el 3)
    (fun _ => bind (clear (l 3)) (fun _ => clear (l 4)) )) hload hEmit
  refine h.mono ?_
  dsimp only [a, r] at ha hr ⊢
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
