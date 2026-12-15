/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostFinalGapMachine
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostWireChainRows
import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingListMachine

/-!
# Scanning the whole switch schedule to print the wire edges

Each ordinary iteration consumes one switch record and prints its incoming gap. The empty
case prints the final gap, not an empty block. The resulting output-base word is ready for the
caps, and the bound charges all processed suffixes as well as all edge writes.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- Select the branch from the presence of a switch record; the terminal gap is printed once. -/
noncomputable def emitWireChainStep (l : Fin 22 ↪ K) : Program K Bool :=
  bind (empty (l 20)) fun done =>
    if done then bind (emitFinalGap l) (fun _ => pure false) else
      bind (emitInteriorGap l) (fun _ => pure true)

/-- The complete chain scan from preloaded input-boundary addresses. -/
noncomputable def emitWireChain (l : Fin 22 ↪ K) : Program K Unit := iterate (emitWireChainStep l)

/-- The actual full wire scan with a uniform bound on every generated operand and suffix word. -/
theorem emitWireChain_run (l : Fin 22 ↪ K) (S : Store K) (left : LayerAddress)
    (base stride N L : ℕ) {n : ℕ} (ps : List (Fin n × Fin n))
    (hr : GapReady l S left base ps stride) (hL : left.Bounded N)
    (hN : base + ps.length * stride ≤ N) (hs : stride ≤ N) (hn : n ≤ N)
    (hWord : (S (l 20)).length ≤ L) :
    ∃ T, Works (emitWireChain l) ((ps.length + 1) * (interiorGapBound n N L + 2)) S
        (some ((), T)) ∧
      T (l 3) = cnt true (base + ps.length * stride) ∧ T (l 20) = [] ∧
      (∀ k ∈ finishedGapScratch l, T k = []) ∧
      T (l 15) = (bitEncode (wireChainRows left base stride ps)).reverse ++ S (l 15) ∧
      (∀ k, (∀ i : Fin 6, k ≠ l (Fin.castLE (by decide) i)) → k ≠ l 15 → k ≠ l 20 → T k = S k) := by
  let B := interiorGapBound n N L + 2
  let next (done : Bool) : Program K Bool := if done then
    bind (emitFinalGap l) (fun _ => pure false) else bind (emitInteriorGap l) (fun _ => pure true)
  induction ps generalizing S left base with
  | nil =>
    have hb : base ≤ N := by simpa only [List.length_nil, Nat.zero_mul, Nat.add_zero] using hN
    obtain ⟨T, hRun, htBase, htEnd, htClear, htRows, htFrame⟩ :=
      emitFinalGap_run l S left base stride N n hr hL hb hn
    have hSrc : S (l 20) = [] := hr.suffix
    have hEmpty : Works (empty (l 20)) 1 S (some (true, S)) := by
      simpa only [hSrc, List.isEmpty_nil] using empty_run (l 20) S
    have hNext : Works (next true) _ S (some (false, T)) :=
      bind_some (q := fun _ => pure false) hRun (pure_run false T)
    have h := repeat_stop (bind_some (q := next) hEmpty hNext)
    refine ⟨T, h.mono ?_, ?_, htEnd, htClear, ?_, ?_⟩
    · simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
      dsimp only [interiorGapBound]
      omega
    · simpa only [List.length_nil, Nat.zero_mul, Nat.add_zero] using htBase
    · simpa only [wireChainRows, chainAddresses, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] using htRows
    · intro k h hk _
      apply htFrame k _ hk
      simp only [finishedGapScratch, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h 0, h 1, h 2, h 4, h 5⟩
  | cons p ps ih =>
    let right : LayerAddress := (base, p.1.val, p.2.val)
    have hN' : (base + stride) + ps.length * stride ≤ N := by
      simp only [List.length_cons, Nat.succ_mul] at hN
      omega
    have hb : base ≤ N := by omega
    obtain ⟨T, hRun, ht, htRows, htFrame⟩ :=
      emitInteriorGap_run l S left base stride N L p ps hr hL hb hs hn hWord
    have hSrc : S (l 20) = switchPairWord p.1.val p.2.val ++ switchRecordsWord ps := hr.suffix
    have hNot : (S (l 20)).isEmpty = false := by
      rw [hSrc]
      have h : 0 < (switchPairWord p.1.val p.2.val).length := by
        simp only [switchPairWord, List.length_append, length_delimit]
        omega
      cases h' : switchPairWord p.1.val p.2.val with
      | nil => simp only [h', List.length_nil] at h; omega
      | cons => rfl
    have hEmpty : Works (empty (l 20)) 1 S (some (false, S)) := by
      simpa only [hNot] using empty_run (l 20) S
    have hNext : Works (next false) _ S (some (true, T)) :=
      bind_some (q := fun _ => pure true) hRun (pure_run true T)
    have hStep : Works (emitWireChainStep l) B S (some (true, T)) :=
      (bind_some (q := next) hEmpty hNext).mono (by dsimp only [B]; omega)
    have hTWord : (T (l 20)).length ≤ L := by
      rw [ht.suffix]
      rw [hSrc, List.length_append] at hWord
      omega
    have hTR : right.Bounded N := ⟨hb, p.1.isLt.le.trans hn, p.2.isLt.le.trans hn⟩
    obtain ⟨U, hU, huBase, huEnd, huClear, huRows, huFrame⟩ :=
      ih T right (base + stride) ht hTR hN' hTWord
    refine ⟨U, (repeat_more hStep hU).mono ?_, ?_, huEnd, huClear, ?_, ?_⟩
    · simp only [List.length_cons, Nat.succ_mul]
      dsimp only [B]
      omega
    · have h : base + stride + ps.length * stride = base + (p :: ps).length * stride := by
        simp only [List.length_cons, Nat.succ_mul]
        omega
      rwa [h] at huBase
    · have h : wireChainRows left base stride (p :: ps) =
          gapWireRows left right n ++ wireChainRows right (base + stride) stride ps := rfl
      rw [h, encodeEdgeRows_append, List.reverse_append, List.append_assoc, ← htRows]
      exact huRows
    · intro k h ho hs
      exact (huFrame k h ho hs).trans (htFrame k h ho hs)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
