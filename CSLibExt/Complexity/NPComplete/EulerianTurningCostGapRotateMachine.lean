/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGapWireRows
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackMoveReplace

/-!
# Advancing the loaded addresses between consecutive wire gaps

The current right address becomes the next left address. The next right layer's vertex base
advances by the fixed stride `q-1`, leaving its switch fields empty for the next schedule
record. Only generated counts are read or written.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The six consecutive address words: left triple then right triple. -/
def gapAddressesWord (left right : LayerAddress) : Fin 6 → List Bool :=
  ![cnt true left.1, cnt true left.2.1, cnt true left.2.2,
    cnt true right.1, cnt true right.2.1, cnt true right.2.2]

/-- The six-value postcondition for the rotated gap, with empty next switch fields. -/
def gapRotateStore (l : Fin 8 ↪ K) (S : Store K) (right : LayerAddress) (stride : ℕ) : Store K :=
  let T := setTwo S (l 3) (l 0) [] (cnt true right.1)
  let U := setTwo T (l 4) (l 1) [] (cnt true right.2.1)
  let V := setTwo U (l 5) (l 2) [] (cnt true right.2.2)
  update V (l 3) (cnt true (right.1 + stride))

/-- For the next right base, append the new left base and the fixed layer stride. -/
noncomputable def advanceRightBase (l : Fin 8 ↪ K) : Program K Unit :=
  bind (copy (l 0) (l 3) (l 7)) (fun _ => copy (l 6) (l 3) (l 7))

/-- The base computation preserves both inputs and restores its copy scratch. -/
theorem advanceRightBase_run (l : Fin 8 ↪ K) (S : Store K) (base stride : ℕ)
    (h₀ : S (l 0) = cnt true base) (h₃ : S (l 3) = []) (h₆ : S (l 6) = cnt true stride)
    (h₇ : S (l 7) = []) :
    Works (advanceRightBase l) (2 * base + 2 * stride + 4) S
      (some ((), update S (l 3) (cnt true (base + stride)))) := by
  let T := update S (l 3) (cnt true base)
  have ne {i j : Fin 8} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have ha := addUnary_run (l 0) (l 3) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S base 0 h₀ h₃ h₇
  rw [Nat.add_zero] at ha
  have ht₆ : T (l 6) = cnt true stride := (update_of_ne (ne (by decide)) _ _).trans h₆
  have ht₃ : T (l 3) = cnt true base := update_self _ _ _
  have ht₇ : T (l 7) = [] := (update_of_ne (ne (by decide)) _ _).trans h₇
  have hb := addUnary_run (l 6) (l 3) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) T stride base ht₆ ht₃ ht₇
  simp only [T, update_idem, Nat.add_comm stride base] at hb
  exact (bind_some (q := fun _ => copy (l 6) (l 3) (l 7)) ha hb).mono (by omega)

/-- Overwrite the previous left address, then initialize the next right base. -/
noncomputable def rotateGap (l : Fin 8 ↪ K) : Program K Unit :=
  bind (moveReplace (l 3) (l 0)) fun _ =>
    bind (moveReplace (l 4) (l 1)) fun _ =>
      bind (moveReplace (l 5) (l 2)) (fun _ => advanceRightBase l)

/-- The actual rotation run has a linear bound in the old and new address lengths. -/
theorem rotateGap_run (l : Fin 8 ↪ K) (S : Store K) (left right : LayerAddress) (stride N : ℕ)
    (hL : left.Bounded N) (hR : right.Bounded N) (hs : stride ≤ N)
    (h : ∀ i : Fin 6, S (l (Fin.castLE (by decide) i)) = gapAddressesWord left right i)
    (h₆ : S (l 6) = cnt true stride) (h₇ : S (l 7) = []) :
    Works (rotateGap l) (10 * N + 10) S (some ((), gapRotateStore l S right stride)) := by
  let T := setTwo S (l 3) (l 0) [] (cnt true right.1)
  let U := setTwo T (l 4) (l 1) [] (cnt true right.2.1)
  let V := setTwo U (l 5) (l 2) [] (cnt true right.2.2)
  have ne {i j : Fin 8} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have h₀ : S (l 0) = cnt true left.1 := h 0
  have h₁ : S (l 1) = cnt true left.2.1 := h 1
  have h₂ : S (l 2) = cnt true left.2.2 := h 2
  have h₃ : S (l 3) = cnt true right.1 := h 3
  have h₄ : S (l 4) = cnt true right.2.1 := h 4
  have h₅ : S (l 5) = cnt true right.2.2 := h 5
  have ha := moveReplace_run (l 3) (l 0) (ne (by decide)) S
  rw [h₃, h₀] at ha
  simp only [cnt, List.reverse_replicate, List.length_replicate] at ha
  have ht₄ : T (l 4) = cnt true right.2.1 := by simp [T, setTwo, h₄]
  have ht₁ : T (l 1) = cnt true left.2.1 := by simp [T, setTwo, h₁]
  have hb := moveReplace_run (l 4) (l 1) (ne (by decide)) T
  rw [ht₄, ht₁] at hb
  simp only [cnt, List.reverse_replicate, List.length_replicate] at hb
  have hu₅ : U (l 5) = cnt true right.2.2 := by simp [U, T, setTwo, h₅]
  have hu₂ : U (l 2) = cnt true left.2.2 := by simp [U, T, setTwo, h₂]
  have hc := moveReplace_run (l 5) (l 2) (ne (by decide)) U
  rw [hu₅, hu₂] at hc
  simp only [cnt, List.reverse_replicate, List.length_replicate] at hc
  have hv₀ : V (l 0) = cnt true right.1 := by simp [V, U, T, setTwo]
  have hv₃ : V (l 3) = [] := by simp [V, U, T, setTwo]
  have hv₆ : V (l 6) = cnt true stride := by simp [V, U, T, setTwo, h₆]
  have hv₇ : V (l 7) = [] := by simp [V, U, T, setTwo, h₇]
  have hAdvance := advanceRightBase_run l V right.1 stride hv₀ hv₃ hv₆ hv₇
  have hTail := bind_some (q := fun _ => advanceRightBase l) hc hAdvance
  have hMid := bind_some (q := fun _ =>
    bind (moveReplace (l 5) (l 2)) (fun _ => advanceRightBase l)) hb hTail
  have hRun := bind_some (q := fun _ => bind (moveReplace (l 4) (l 1)) fun _ =>
    bind (moveReplace (l 5) (l 2)) (fun _ => advanceRightBase l)) ha hMid
  obtain ⟨hla, hlb, hlc⟩ := hL
  obtain ⟨hra, hrb, hrc⟩ := hR
  exact hRun.mono (by omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
