/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokeListStep

/-!
# Bounded emission of the whole spoke block

The exact free-terminal prefix determines each input vertex index. The machine bound charges
all ring visits in the size list, including reads of their remaining frame words. The result
preserves the full clause-terminal table and all scratch stacks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- The whole scan composes the exact list-order results without identifying any edge rows.
theorem emitSpokeList_run (l : Fin 20 ↪ K) (S : Store K) (rows : List (List Bool))
    (sizes : List ℕ) (base total j N L W : ℕ)
    (hr : SpokeListReady l S rows sizes base total j L W)
    (hb : base + 3 * sizes.sum ≤ N) (ht : total ≤ N) (hj : j + 2 * sizes.sum ≤ N) :
    ∃ T, Works (emitSpokeList l) ((sizes.length + 1) * spokeListStepBound N L W) S
        (some ((), T)) ∧
      T (l 2) = cnt true (base + 3 * sizes.sum) ∧ T (l 19) = [] ∧
      T (l 4) = cnt true (j + (allSpokeLabels rows base sizes).length) ∧
      T (l 6) = (bitEncode (spokeRowsFrom total j (allSpokeLabels rows base sizes))).reverse
        ++ S (l 6) ∧ (∀ k, SpokeListOutside l k → T k = S k) := by
  let B := spokeListStepBound N L W
  induction sizes generalizing S base j with
  | nil =>
    have he : S (l 19) = [] := hr.sizeWord
    have hc : Works (empty (l 19)) 1 S (some (true, S)) := by
      simpa only [he, List.isEmpty_nil] using empty_run (l 19) S
    let next (done : Bool) : Program K Bool := if done then pure false else
      bind (splitFrame (l 19) (l 1) (l 0)) fun _ =>
        bind (emitCountedSpokes (spokeListRingLayout l)) (fun _ => pure true)
    have hs : Works (emitSpokeListStep l) 2 S (some (false, S)) :=
      bind_some (q := next) hc (pure_run false S)
    refine ⟨S, (repeat_stop hs).mono ?_, ?_, he, ?_, ?_, fun _ _ => rfl⟩
    · simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
      dsimp only [spokeListStepBound, countedSpokesBound]
      omega
    · simpa only [List.sum_nil, Nat.mul_zero, Nat.add_zero] using hr.baseWord
    · simpa only [allSpokeLabels, List.length_nil, Nat.add_zero] using hr.wireWord
    · change S (l 6) = [] ++ S (l 6)
      rfl
  | cons m ms ih =>
    let vs := spokeRingFree rows base m m
    have hBase : base + 3 * m + 3 * ms.sum ≤ N := by
      simpa only [List.sum_cons, Nat.mul_add, Nat.add_assoc] using hb
    have hJ : j + 2 * m + 2 * ms.sum ≤ N := by
      simpa only [List.sum_cons, Nat.mul_add, Nat.add_assoc] using hj
    have hLen : vs.length ≤ 2 * m := spokeRingFree_length_le rows base m m
    obtain ⟨A, hRun, haReady, haRows, haFrame⟩ :=
      emitSpokeListStep_cons_run l S rows m ms base total j N L W hr (by omega) ht (by omega)
    obtain ⟨T, hNext, hBaseWord, hEnd, hIndex, hRows, hFrame⟩ :=
      ih A (base + 3 * m) (j + vs.length) haReady hBase (by omega)
    refine ⟨T, (repeat_more hRun hNext).mono ?_, ?_, hEnd, ?_, ?_, ?_⟩
    · change B + (ms.length + 1) * B ≤ ((m :: ms).length + 1) * B
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · simpa only [List.sum_cons, Nat.mul_add, Nat.add_assoc] using hBaseWord
    · simpa only [allSpokeLabels, List.length_append, Nat.add_assoc, vs] using hIndex
    · simp only [allSpokeLabels, spokeRowsFrom_append, encodeEdgeRows_append,
        List.reverse_append, List.append_assoc]
      rw [← haRows]
      exact hRows
    · intro k hk
      exact (hFrame k hk).trans (haFrame k hk)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
