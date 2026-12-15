/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostInteriorGapMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackClearWords

/-!
# The output-boundary iteration of the wire-gap scan

An empty remaining schedule selects the artificial right address `(base, q, q)`. Print this
last gap and reclaim the two switch pairs and the left base. The right base remains available
for the output caps and the final vertex count.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The temporary address registers which are not needed by the cap pass. -/
def finishedGapScratch (l : Fin 22 ↪ K) : List K := [l 0, l 1, l 2, l 4, l 5]

/-- Print the final gap using the output-boundary switch positions and reclaim scratch. -/
noncomputable def emitFinalGap (l : Fin 22 ↪ K) : Program K Unit :=
  bind (copy (l 19) (l 4) (l 6)) fun _ => bind (copy (l 19) (l 5) (l 6)) fun _ =>
    bind (emitLoadedGap (gapLoopPrintLayout l)) (fun _ => clearWords (finishedGapScratch l))

/-- The terminal step returns the right base and exact last gap, preserving outside stacks. -/
theorem emitFinalGap_run (l : Fin 22 ↪ K) (S : Store K) (left : LayerAddress)
    (base stride N n : ℕ) (hr : GapReady l S left base ([] : List (Fin n × Fin n)) stride)
    (hL : left.Bounded N) (hb : base ≤ N) (hn : n ≤ N) :
    ∃ T, Works (emitFinalGap l) (loadedGapBound n N + 9 * N + 10) S (some ((), T)) ∧
      T (l 3) = cnt true base ∧ T (l 20) = [] ∧
      (∀ k ∈ finishedGapScratch l, T k = []) ∧
      T (l 15) = (bitEncode (gapWireRows left (base, n, n) n)).reverse ++ S (l 15) ∧
      (∀ k, k ∉ finishedGapScratch l → k ≠ l 15 → T k = S k) := by
  let p := gapLoopPrintLayout l
  let right : LayerAddress := (base, n, n)
  let A := update S (l 4) (cnt true n)
  let B := setTwo S (l 4) (l 5) (cnt true n) (cnt true n)
  let word := (bitEncode (gapWireRows left right n)).reverse ++ S (l 15)
  let C := update B (l 15) word
  let T := clearWordsStore (finishedGapScratch l) C
  have ne {i j : Fin 22} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hCopy₁ := addUnary_run (l 19) (l 4) (l 6) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S n 0 hr.width hr.rightFirst (hr.scratch 6 (Or.inl rfl))
  rw [Nat.add_zero] at hCopy₁
  have hA (i : Fin 22) (hi : i ≠ 4) : A (l i) = S (l i) := update_of_ne (ne hi) _ _
  have hCopy₂ := addUnary_run (l 19) (l 5) (l 6) (ne (by decide)) (ne (by decide))
    (ne (by decide)) A n 0 ((hA 19 (by decide)).trans hr.width)
    ((hA 5 (by decide)).trans hr.rightSecond) ((hA 6 (by decide)).trans (hr.scratch 6 (Or.inl rfl)))
  rw [Nat.add_zero] at hCopy₂
  have hB (i : Fin 22) (hi₄ : i ≠ 4) (hi₅ : i ≠ 5) : B (l i) = S (l i) := by
    simp only [B, setTwo, update_of_ne (ne hi₄), update_of_ne (ne hi₅)]
  have hLeft : left.Loaded (gapRowAddress false (containedGapLayout p)) B :=
    ⟨(hB 0 (by decide) (by decide)).trans hr.leftLoaded.1,
      (hB 1 (by decide) (by decide)).trans hr.leftLoaded.2.1,
      (hB 2 (by decide) (by decide)).trans hr.leftLoaded.2.2⟩
  have hRight : right.Loaded (gapRowAddress true (containedGapLayout p)) B := by
    refine ⟨(hB 3 (by decide) (by decide)).trans hr.baseWord, ?_, ?_⟩
    · change B (l 4) = cnt true n; simp [B, setTwo]
    · exact update_self _ _ _
  have hScratch (i : Fin 22) (hi : GapScratchIndex i) : B (l i) = [] := by
    have h : ∀ i : Fin 22, GapScratchIndex i → i ≠ 4 ∧ i ≠ 5 := by decide
    exact (hB i (h i hi).1 (h i hi).2).trans (hr.scratch i hi)
  have hWork (i : Fin 20) (hi : (7 ≤ i.val ∧ i.val < 15) ∨
      (16 ≤ i.val ∧ i.val < 19)) : B (p i) = [] := hScratch _ (Or.inr hi)
  have hPrint := emitLoadedGap_run p B left right n N hL ⟨hb, hn, hn⟩ hn hLeft hRight
    ((hB 19 (by decide) (by decide)).trans hr.width) (hScratch 6 (Or.inl rfl)) hWork
  have hOut : B (p 15) = S (l 15) := hB 15 (by decide) (by decide)
  rw [hOut] at hPrint
  have hc₀ : C (l 0) = cnt true left.1 := (update_of_ne (ne (by decide)) _ _).trans hLeft.1
  have hc₁ : C (l 1) = cnt true left.2.1 := (update_of_ne (ne (by decide)) _ _).trans hLeft.2.1
  have hc₂ : C (l 2) = cnt true left.2.2 := (update_of_ne (ne (by decide)) _ _).trans hLeft.2.2
  have hc₄ : C (l 4) = cnt true n := (update_of_ne (ne (by decide)) _ _).trans hRight.2.1
  have hc₅ : C (l 5) = cnt true n := (update_of_ne (ne (by decide)) _ _).trans hRight.2.2
  have hClear := clearWords_run (finishedGapScratch l) C
  have hCost : clearWordsBound (finishedGapScratch l) C =
      left.1 + left.2.1 + left.2.2 + 2 * n + 6 := by
    simp [finishedGapScratch, clearWordsBound, hc₀, hc₁, hc₂, hc₄, hc₅, cnt]
    omega
  rw [hCost] at hClear
  have hLast := bind_some (q := fun _ => clearWords (finishedGapScratch l)) hPrint hClear
  have hNext := bind_some (q := fun _ => bind (emitLoadedGap p)
    (fun _ => clearWords (finishedGapScratch l))) hCopy₂ hLast
  have hRun := bind_some (q := fun _ => bind (copy (l 19) (l 5) (l 6)) fun _ =>
    bind (emitLoadedGap p) (fun _ => clearWords (finishedGapScratch l))) hCopy₁ hNext
  have hTime : Works (emitFinalGap l) (loadedGapBound n N + 9 * N + 10) S (some ((), T)) := by
    obtain ⟨ha, hb, hc⟩ := hL
    exact hRun.mono (by omega)
  refine ⟨T, hTime, ?_, ?_, ?_, ?_, ?_⟩
  · simp [T, C, B, setTwo, finishedGapScratch, clearWordsStore, hr.baseWord]
  · simp [T, C, B, setTwo, finishedGapScratch, clearWordsStore, hr.suffix, switchRecordsWord]
  · intro k hk
    simp only [finishedGapScratch, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [T, finishedGapScratch, clearWordsStore]
  · simp [T, C, finishedGapScratch, clearWordsStore, word, right]
  · intro k hk ho
    have hi (j : Fin 22) (hj : j ∈ [0, 1, 2, 4, 5]) : k ≠ l j := by
      intro h
      apply hk
      rw [h]
      change l j ∈ ([0, 1, 2, 4, 5] : List (Fin 22)).map l
      exact List.mem_map_of_mem hj
    simp only [T, clearWordsStore, ite_eq_right hk, C, B, setTwo, update_of_ne ho,
      update_of_ne (hi 4 (by decide)), update_of_ne (hi 5 (by decide))]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
