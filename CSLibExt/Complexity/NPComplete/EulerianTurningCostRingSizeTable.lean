/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingSizePayload
import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun
import Mathlib.Tactic.FinCases

/-!
# The framed table of all generated ring sizes

Scan compact names in order, retain the occurrence table, and return the reverse frame list
of ring sizes. Repeated scans never consume the original table. The size of each emitted frame,
as well as the step bound, is polynomial in the bit lengths of the two input tables.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Matched with a `Fin 16` size-payload layout, the first four registers hold the scan. -/
noncomputable def makeRingSizeTable (l : Fin 16 ↪ K) : Program K Unit :=
  mapFrames ((Fin.castLEEmb (by decide : 4 ≤ 16)).trans l) (ringSizeScanPayload l)

/-- The forward word of all per-name counts. -/
def ringSizeTable (rows keys : List (List Bool)) : List Bool := keys.flatMap (ringSizeFrame rows)

private theorem framePayload_length_le {w : List Bool} (xs : List (List Bool)) (h : w ∈ xs) :
    w.length ≤ (xs.flatMap delimit).length := by
  induction xs with
  | nil => exact (List.not_mem_nil h).elim
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have ht := ih h; omega

/-- The machine writes every size in compact order; its exact store restores all scratch and
keeps the read-only occurrence word unchanged. -/
theorem makeRingSizeTable_run (l : Fin 16 ↪ K) (S : Store K) (rows keys : List (List Bool)) (N : ℕ)
    (h₀ : S (l 0) = keys.flatMap delimit) (h₄ : S (l 4) = rows.flatMap delimit)
    (hN₀ : (S (l 0)).length ≤ N) (hN₄ : (S (l 4)).length ≤ N)
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = [])
    (he : ∀ i : Fin 16, 5 ≤ i.val → S (l i) = []) :
    Works (makeRingSizeTable l) ((N + 1) * ((N + 1) * (5 * N + 12) + 19 * N + 25)) S
      (some ((), setTwo S (l 0) (l 3) [] ((ringSizeTable rows keys).reverse ++ S (l 3)))) := by
  let p := (Fin.castLEEmb (by decide : 4 ≤ 16)).trans l
  let B := (N + 1) * (5 * N + 12) + 13 * N + N + 16
  let safe (T : Store K) := T (l 4) = rows.flatMap delimit ∧ (T (l 4)).length ≤ N ∧
    ∀ i : Fin 16, 5 ≤ i.val → T (l i) = []
  have outside (i : Fin 16) (hi : 4 ≤ i.val) : l i ∉ Set.range p := by
    rintro ⟨j, he⟩
    have h := congrArg (fun k : Fin 16 => k.val) (l.injective he)
    change j.val = i.val at h
    have hj := j.isLt
    omega
  have hSafe (A T : Store K) (h : ∀ k, k ∉ Set.range p → T k = A k) : safe A → safe T := by
    rintro ⟨ha, hn, he⟩
    have heq := h (l 4) (outside 4 (by decide))
    refine ⟨heq.trans ha, by rw [heq]; exact hn, fun i hi => ?_⟩
    exact (h _ (outside i (by omega))).trans (he i hi)
  have hb (w : List Bool) (hw : w ∈ keys) (A : Store K) (hA : safe A) (h : A (p 1) = w) :
      Works (ringSizeScanPayload l) B A (some ((), update A (p 1) (ringSizeFrame rows w))) := by
    have hW := framePayload_length_le keys hw
    rw [← h₀] at hW
    exact ringSizeScanPayload_run l A rows w N N hA.1 hA.2.1 h (hW.trans hN₀) hA.2.2
  have hCount : rows.length ≤ N := by
    rw [h₄] at hN₄
    exact (frameCount_le rows).trans hN₄
  have hemit (q : List Bool) (_ : q ∈ keys) : (ringSizeFrame rows q).length ≤ 4 * N + 3 := by
    have h : numWordMatches q rows ≤ N := (List.length_filter_le _ _).trans hCount
    simp only [ringSizeFrame, length_delimit, cnt, List.length_replicate]
    omega
  obtain ⟨T, hr, ht₀, ht₁, ht₂, ht₃, hRest⟩ :=
    mapFrames_run p (ringSizeScanPayload l) (ringSizeFrame rows) safe hSafe B N (4 * N + 3) keys
      hb hemit S ⟨h₄, hN₄, he⟩ h₀ hN₀ h₁ h₂
  change T (l 0) = [] at ht₀
  change T (l 1) = [] at ht₁
  change T (l 2) = [] at ht₂
  change T (l 3) = (ringSizeTable rows keys).reverse ++ S (l 3) at ht₃
  have hStore : T = setTwo S (l 0) (l 3) [] ((ringSizeTable rows keys).reverse ++ S (l 3)) := by
    have ne {i j : Fin 16} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
    funext k
    by_cases it : k ∈ Set.range p
    · obtain ⟨i, rfl⟩ := it
      fin_cases i
      · change T (l 0) = setTwo S (l 0) (l 3) [] _ (l 0)
        rw [ht₀]
        simp [setTwo, ne (show (0 : Fin 16) ≠ 3 by decide)]
      · change T (l 1) = setTwo S (l 0) (l 3) [] _ (l 1)
        rw [ht₁]
        simp [setTwo, h₁, ne (show (1 : Fin 16) ≠ 3 by decide)]
      · change T (l 2) = setTwo S (l 0) (l 3) [] _ (l 2)
        rw [ht₂]
        simp [setTwo, h₂, ne (show (2 : Fin 16) ≠ 3 by decide)]
      · change T (l 3) = setTwo S (l 0) (l 3) [] _ (l 3)
        rw [ht₃]
        simp [setTwo]
    · have d₀ : k ≠ l 0 := fun e => it ⟨0, e.symm⟩
      have d₃ : k ≠ l 3 := fun e => it ⟨3, e.symm⟩
      rw [hRest k it, setTwo, update_of_ne d₃, update_of_ne d₀]
  rw [hStore] at hr
  have hKeys : keys.length ≤ N := by
    rw [h₀] at hN₀
    exact (frameCount_le keys).trans hN₀
  refine hr.mono ((Nat.mul_le_mul_right _ (Nat.add_le_add_right hKeys 1)).trans ?_)
  apply Nat.mul_le_mul_left
  dsimp only [B]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
