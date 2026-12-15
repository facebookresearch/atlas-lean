/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostGapRotateMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostLoadedGapMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchPairRead

/-!
# One interior iteration of the wire-gap scan

Read exactly one switch, generate its incoming gap, and advance the addresses. The schedule
cursor, addresses, and reverse edge rows are the only changes. The original wire count and
stride are preserved by every iteration.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The shared register layout for an actual gap traversal. -/
def gapLoopPrintLayout (l : Fin 22 ↪ K) : Fin 20 ↪ K :=
  (Fin.castLEEmb (by decide : 20 ≤ 22)).trans l

/-- The schedule is at 20, its next pair at 4–5, and read scratch at 6. -/
def gapLoopReadIndices : Fin 4 ↪ Fin 22 where
  toFun i := if i = 0 then 20 else ⟨i.val + 3, by have := i.isLt; omega⟩
  inj' := by decide

/-- The width-derived stride is stored outside the temporary gap layout. -/
def gapLoopRotateIndices : Fin 8 ↪ Fin 22 where
  toFun i := if i = 6 then 21 else if i = 7 then 6 else ⟨i.val, by have := i.isLt; omega⟩
  inj' := by decide

/-- Slots which must start and end every gap print empty. -/
abbrev GapScratchIndex (i : Fin 22) :=
  i = 6 ∨ (7 ≤ i.val ∧ i.val < 15) ∨ (16 ≤ i.val ∧ i.val < 19)

/-- The ready state before loading the right switch, with exact addresses and read-only width. -/
structure GapReady (l : Fin 22 ↪ K) (S : Store K) (left : LayerAddress) (base : ℕ)
    {n : ℕ} (ps : List (Fin n × Fin n)) (stride : ℕ) : Prop where
  leftLoaded : left.Loaded (gapRowAddress false (containedGapLayout (gapLoopPrintLayout l))) S
  baseWord : S (l 3) = cnt true base
  rightFirst : S (l 4) = []
  rightSecond : S (l 5) = []
  scratch : ∀ i : Fin 22, GapScratchIndex i → S (l i) = []
  width : S (l 19) = cnt true n
  suffix : S (l 20) = switchRecordsWord ps
  strideWord : S (l 21) = cnt true stride

/-- Reading a known nonempty schedule tail, printing its gap, and advancing the addresses. -/
noncomputable def emitInteriorGap (l : Fin 22 ↪ K) : Program K Unit :=
  bind (readSwitchPair (gapLoopReadIndices.trans l)) fun _ =>
    bind (emitLoadedGap (gapLoopPrintLayout l)) (fun _ => rotateGap (gapLoopRotateIndices.trans l))

/-- The complete charged bound of an interior step before the outer loop test. -/
def interiorGapBound (n N L : ℕ) : ℕ := 2 * L + 9 + loadedGapBound n N + (10 * N + 10)

/-- This exact transition preserves every stack outside the cursor, address fields and rows. -/
theorem emitInteriorGap_run (l : Fin 22 ↪ K) (S : Store K) (left : LayerAddress)
    (base stride N L : ℕ) {n : ℕ} (p : Fin n × Fin n) (ps : List (Fin n × Fin n))
    (hr : GapReady l S left base (p :: ps) stride) (hL : left.Bounded N)
    (hb : base ≤ N) (hs : stride ≤ N) (hn : n ≤ N) (hWord : (S (l 20)).length ≤ L) :
    ∃ T, Works (emitInteriorGap l) (interiorGapBound n N L) S (some ((), T)) ∧
      GapReady l T (base, p.1.val, p.2.val) (base + stride) ps stride ∧
      T (l 15) = (bitEncode (gapWireRows left (base, p.1.val, p.2.val) n)).reverse ++ S (l 15) ∧
      (∀ k, (∀ i : Fin 6, k ≠ l (Fin.castLE (by decide) i)) → k ≠ l 15 → k ≠ l 20 → T k = S k) := by
  let readLayout := gapLoopReadIndices.trans l
  let printLayout := gapLoopPrintLayout l
  let rotateLayout := gapLoopRotateIndices.trans l
  let right : LayerAddress := (base, p.1.val, p.2.val)
  let R := setTwo (update S (l 20) (switchRecordsWord ps)) (l 4) (l 5)
    (cnt true right.2.1) (cnt true right.2.2)
  let word := (bitEncode (gapWireRows left right n)).reverse ++ S (l 15)
  let U := update R (l 15) word
  let T := gapRotateStore rotateLayout U right stride
  have ne {i j : Fin 22} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hRead := readSwitchPair_run readLayout S p ps L hr.suffix hWord hr.rightFirst hr.rightSecond
    (hr.scratch 6 (Or.inl rfl))
  have hR (i : Fin 22) (h₄ : i ≠ 4) (h₅ : i ≠ 5) (h₂₀ : i ≠ 20) : R (l i) = S (l i) := by
    simp only [R, setTwo, update_of_ne (ne h₄), update_of_ne (ne h₅), update_of_ne (ne h₂₀)]
  have hLeft : left.Loaded (gapRowAddress false (containedGapLayout printLayout)) R :=
    ⟨(hR 0 (by decide) (by decide) (by decide)).trans hr.leftLoaded.1,
      (hR 1 (by decide) (by decide) (by decide)).trans hr.leftLoaded.2.1,
      (hR 2 (by decide) (by decide) (by decide)).trans hr.leftLoaded.2.2⟩
  have hRight : right.Loaded (gapRowAddress true (containedGapLayout printLayout)) R := by
    refine ⟨(hR 3 (by decide) (by decide) (by decide)).trans hr.baseWord, ?_, ?_⟩
    · change R (l 4) = cnt true right.2.1
      simp [R, setTwo]
    · exact update_self _ _ _
  have hWork (i : Fin 22) (hi : GapScratchIndex i) : R (l i) = [] := by
    have h : ∀ i : Fin 22, GapScratchIndex i → i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 20 := by decide
    obtain ⟨h₄, h₅, h₂₀⟩ := h i hi
    exact (hR i h₄ h₅ h₂₀).trans (hr.scratch i hi)
  have hWork' (i : Fin 20) (hi : (7 ≤ i.val ∧ i.val < 15) ∨
      (16 ≤ i.val ∧ i.val < 19)) : R (printLayout i) = [] := hWork _ (Or.inr hi)
  have hRB : right.Bounded N := ⟨hb, p.1.isLt.le.trans hn, p.2.isLt.le.trans hn⟩
  have hWidth := (hR 19 (by decide) (by decide) (by decide)).trans hr.width
  have hPrint := emitLoadedGap_run printLayout R left right n N hL hRB hn hLeft hRight hWidth
    (hWork 6 (Or.inl rfl)) hWork'
  have hOld : R (printLayout 15) = S (l 15) := hR 15 (by decide) (by decide) (by decide)
  rw [hOld] at hPrint
  have u₀ : U (l 0) = cnt true left.1 := (update_of_ne (ne (by decide)) _ _).trans hLeft.1
  have u₁ : U (l 1) = cnt true left.2.1 := (update_of_ne (ne (by decide)) _ _).trans hLeft.2.1
  have u₂ : U (l 2) = cnt true left.2.2 := (update_of_ne (ne (by decide)) _ _).trans hLeft.2.2
  have u₃ : U (l 3) = cnt true right.1 := (update_of_ne (ne (by decide)) _ _).trans hRight.1
  have u₄ : U (l 4) = cnt true right.2.1 := (update_of_ne (ne (by decide)) _ _).trans hRight.2.1
  have u₅ : U (l 5) = cnt true right.2.2 := (update_of_ne (ne (by decide)) _ _).trans hRight.2.2
  have hAr (i : Fin 6) :
      U (rotateLayout (Fin.castLE (by decide) i)) = gapAddressesWord left right i := by
    fin_cases i
    · exact u₀
    · exact u₁
    · exact u₂
    · exact u₃
    · exact u₄
    · exact u₅
  have hStride : U (l 21) = cnt true stride := (update_of_ne (ne (by decide)) _ _).trans
    ((hR 21 (by decide) (by decide) (by decide)).trans hr.strideWord)
  have hRotate := rotateGap_run rotateLayout U left right stride N hL hRB hs hAr hStride
    ((update_of_ne (ne (by decide)) _ _).trans (hWork 6 (Or.inl rfl)))
  have hRun := bind_some (q := fun _ => bind (emitLoadedGap printLayout)
    (fun _ => rotateGap rotateLayout)) hRead (bind_some (q := fun _ => rotateGap rotateLayout)
      hPrint hRotate)
  have hOutside (k : K) (h : ∀ i : Fin 6, k ≠ l (Fin.castLE (by decide) i)) : T k = U k := by
    have hh₀ := h 0
    have hh₁ := h 1
    have hh₂ := h 2
    have hh₃ := h 3
    have hh₄ := h 4
    have hh₅ := h 5
    change k ≠ l 0 at hh₀; change k ≠ l 1 at hh₁; change k ≠ l 2 at hh₂
    change k ≠ l 3 at hh₃; change k ≠ l 4 at hh₄; change k ≠ l 5 at hh₅
    change (update (setTwo (setTwo (setTwo U (l 3) (l 0) [] (cnt true right.1))
      (l 4) (l 1) [] (cnt true right.2.1)) (l 5) (l 2) [] (cnt true right.2.2))
      (l 3) (cnt true (right.1 + stride))) k = _
    simp only [setTwo, update_of_ne hh₀, update_of_ne hh₁, update_of_ne hh₂, update_of_ne hh₃,
      update_of_ne hh₄, update_of_ne hh₅]
  have hHigh (i : Fin 22) (hi : 6 ≤ i.val) : T (l i) = U (l i) := by
    apply hOutside
    intro j
    apply ne
    intro he
    have h := congrArg (fun a : Fin 22 => a.val) he
    have := j.isLt
    change i.val = j.val at h
    omega
  refine ⟨T, hRun.mono (by dsimp only [interiorGapBound]; omega), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · change T (l 0) = cnt true base
        simp [T, gapRotateStore, rotateLayout, gapLoopRotateIndices, setTwo, right]
      · change T (l 1) = cnt true p.1.val
        simp [T, gapRotateStore, rotateLayout, gapLoopRotateIndices, setTwo, right]
      · change T (l 2) = cnt true p.2.val
        simp [T, gapRotateStore, rotateLayout, gapLoopRotateIndices, setTwo, right]
    · exact update_self _ _ _
    · simp [T, gapRotateStore, rotateLayout, gapLoopRotateIndices, setTwo]
    · simp [T, gapRotateStore, rotateLayout, gapLoopRotateIndices, setTwo]
    · intro i hi
      have h : ∀ i : Fin 22, GapScratchIndex i → 6 ≤ i.val ∧ i ≠ 15 := by decide
      exact (hHigh i (h i hi).1).trans ((update_of_ne (ne (h i hi).2) _ _).trans (hWork i hi))
    · exact (hHigh 19 (by decide)).trans ((update_of_ne (ne (by decide)) _ _).trans hWidth)
    · rw [hHigh 20 (by decide)]
      simp [U, R, setTwo]
    · exact (hHigh 21 (by decide)).trans hStride
  · exact (hHigh 15 (by decide)).trans (update_self _ _ _)
  · intro k h hk₁₅ hk₂₀
    rw [hOutside k h, show U k = R k from update_of_ne hk₁₅ _ _]
    exact (update_of_ne (h 5) _ _).trans
      ((update_of_ne (h 4) _ _).trans (update_of_ne hk₂₀ _ _))

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
