/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCostGeometry
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostJunctionCosts
import Mathlib.Tactic.FinCases

/-!
# Preparing and emitting a local cost block

Load the junction number and the three port group bases into four temporary stacks, write
all eligible ordered port pairs, and reclaim those fields. Every persistent input and every
other caller stack is unchanged.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- Place the four calculated fields before the fixed unit and writer scratch.
def costGeometryWriter (l : Fin 17 ↪ K) : Fin 12 ↪ K :=
  (Fin.castLEEmb (by decide : 12 ≤ 17)).trans l

-- Input words are the vertex base, edge base, size, position, and cyclic predecessor.
def costGeometryWords (vb eb m i prev : ℕ) : Fin 5 → ℕ := ![vb, eb, m, i, prev]

-- The bounded subroutine for a junction with its exact input counts already in place.
noncomputable def emitGeometryCosts (l : Fin 17 ↪ K) : Program K Unit :=
  bind (loadCostGeometryFields l [0, 1, 2, 3]) fun _ =>
    bind (emitJunctionCosts (costGeometryWriter l)) fun _ => clearWords [l 0, l 1, l 2, l 3]

-- This bound counts all 64 candidates, even when most of them vanish.
def geometryCostsBound (N : ℕ) : ℕ :=
  4 * (12 * N + 16) + 1 + (64 * costCandidateBound (6 * N) + 1) + 24 * N + 5

-- Restored scratch is part of the postcondition, not an input-size estimate.
theorem emitGeometryCosts_run (l : Fin 17 ↪ K) (S : Store K) (g : Fin 5 → ℕ) (N : ℕ)
    (hN : ∀ i, g i ≤ N) (hG : ∀ i, S (l (costOperandRegister i)) = cnt true (g i))
    (hOne : S (l 4) = cnt true 1)
    (he : ∀ i : Fin 17, i.val < 4 ∨ (5 ≤ i.val ∧ i.val < 11) → S (l i) = []) :
    let bases (i : Fin 3) := costGeometryValue g ⟨i.val + 1, by have := i.isLt; omega⟩
    Works (emitGeometryCosts l) (geometryCostsBound N) S
      (some ((), update S (l 11)
        ((bitEncode (localCostRows (costGeometryValue g 0) bases)).reverse ++ S (l 11)))) := by
  let p := costGeometryWriter l
  let bases (i : Fin 3) := costGeometryValue g ⟨i.val + 1, by have := i.isLt; omega⟩
  let v := costGeometryValue g 0
  let A := costGeometryStore l g S [0, 1, 2, 3]
  let w := (bitEncode (localCostRows v bases)).reverse ++ S (l 11)
  let B := update A (l 11) w
  have ne {i j : Fin 17} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hDest (d : Fin 4) (_ : d ∈ ([0, 1, 2, 3] : List (Fin 4))) :
      S (l (costFieldRegister d)) = [] := he _ (Or.inl d.isLt)
  have hLoad := loadCostGeometryFields_run l S g [0, 1, 2, 3] N hN hG hDest
    (he 7 (by decide)) (by decide)
  have hFrame (k : K) (h0 : k ≠ l 0) (h1 : k ≠ l 1) (h2 : k ≠ l 2) (h3 : k ≠ l 3) :
      A k = S k := by
    change update (update (update (update S (l 0) _) (l 1) _) (l 2) _) (l 3) _ k = _
    simp only [update_of_ne h0, update_of_ne h1, update_of_ne h2, update_of_ne h3]
  have hField (d : Fin 4) : A (l (costFieldRegister d)) = cnt true (costGeometryValue g d) := by
    fin_cases d <;> simp [A, costGeometryStore, costFieldRegister]
  have hBeyond (i : Fin 17) (hi : 4 ≤ i.val) : A (l i) = S (l i) := by
    have hne (j : Fin 17) (hj : j.val < 4) : i ≠ j := fun h => by
      have hn := congrArg Fin.val h
      omega
    exact hFrame _ (ne (hne 0 (by decide))) (ne (hne 1 (by decide)))
      (ne (hne 2 (by decide))) (ne (hne 3 (by decide)))
  have hReady : JunctionCostReady p A v bases := by
    refine ⟨hField 0, ?_, (hBeyond 4 (by decide)).trans hOne, ?_⟩
    · intro i
      exact hField ⟨i.val + 1, by have := i.isLt; omega⟩
    · intro i hi hj
      let j := Fin.castLE (by decide : 12 ≤ 17) i
      exact (hBeyond j (by change 4 ≤ i.val; omega)).trans (he j (Or.inr ⟨hi, hj⟩))
  have hVal (d : Fin 4) : costGeometryValue g d ≤ 6 * N := by
    have h0 := hN 0
    have h1 := hN 1
    have h2 := hN 2
    have h3 := hN 3
    have h4 := hN 4
    fin_cases d <;> simp [costGeometryValue] <;> omega
  have hRows := emitJunctionCosts_run p A v bases (6 * N) (hVal 0)
    (fun i => hVal ⟨i.val + 1, by have := i.isLt; omega⟩) hReady
  have haOut : A (p 11) = S (l 11) := hBeyond 11 (by decide)
  rw [haOut] at hRows
  have hClear := clearWords_run [l 0, l 1, l 2, l 3] B
  have hb (d : Fin 4) : (B (l (costFieldRegister d))).length = costGeometryValue g d := by
    have hn : ∀ d : Fin 4, costFieldRegister d ≠ 11 := by decide
    simp only [B, update_of_ne (ne (hn d)), hField, cnt, List.length_replicate]
  have hClearBound : clearWordsBound [l 0, l 1, l 2, l 3] B ≤ 24 * N + 5 := by
    have h0 := hVal 0
    have h1 := hVal 1
    have h2 := hVal 2
    have h3 := hVal 3
    unfold clearWordsBound
    change ((B (l (costFieldRegister 0))).length + 1 +
      ((B (l (costFieldRegister 1))).length + 1 +
      ((B (l (costFieldRegister 2))).length + 1 +
      ((B (l (costFieldRegister 3))).length + 1 + 0)))) + 1 ≤ _
    rw [hb, hb, hb, hb]
    omega
  have hStore : clearWordsStore [l 0, l 1, l 2, l 3] B = update S (l 11) w := by
    funext k
    by_cases h0 : k = l 0
    · subst k; simp [clearWordsStore, he 0 (by decide)]
    by_cases h1 : k = l 1
    · subst k; simp [clearWordsStore, he 1 (by decide)]
    by_cases h2 : k = l 2
    · subst k; simp [clearWordsStore, he 2 (by decide)]
    by_cases h3 : k = l 3
    · subst k; simp [clearWordsStore, he 3 (by decide)]
    by_cases h11 : k = l 11
    · subst k; simp [clearWordsStore, B]
    simp [clearWordsStore, B, hFrame _ h0 h1 h2 h3, h0, h1, h2, h3, h11]
  rw [hStore] at hClear
  have hRun := bind_some (q := fun _ => bind (emitJunctionCosts p)
    (fun _ => clearWords [l 0, l 1, l 2, l 3])) hLoad
      (bind_some (q := fun _ => clearWords [l 0, l 1, l 2, l 3]) hRows (hClear.mono hClearBound))
  have hFour : ([0, 1, 2, 3] : List (Fin 4)).length = 4 := rfl
  exact hRun.mono (by simp only [geometryCostsBound, hFour]; omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
