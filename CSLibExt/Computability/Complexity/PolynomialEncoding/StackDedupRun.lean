/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackDedupStepRun
public import Mathlib.Data.List.Dedup

/-!
# The full framed-word deduplication run

On canonical frames, the deduplication machine consumes all input and writes the reverse
framed last-occurrence list. The uniform bound depends on the input length, including the
sizes of copied unread suffixes and all comparisons.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Deduplication consumes exactly the input word and produces the canonical kept frames in
reverse order. The rest of the store, including work space, remains unchanged. -/
theorem dedupFrames_run (l : Fin 11 ↪ K) (S : Store K) (rows : List (List Bool)) (N : ℕ)
    (hx : S (l 0) = rows.flatMap delimit) (hN : (S (l 0)).length ≤ N) (he : DedupReady l S) :
    Works (dedupFrames l) ((rows.length + 1) * (7 * N + 9 + (N + 1) * (5 * N + 12))) S
      (some ((), setTwo S (l 0) (l 3) [] ((rows.dedup.flatMap delimit).reverse ++ S (l 3)))) := by
  let B := 7 * N + 9 + (N + 1) * (5 * N + 12)
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := fun he => h (l.injective he)
  induction rows generalizing S with
  | nil =>
    have hE : Works (empty (l 0)) 1 S (some (true, S)) := by
      simpa [hx] using empty_run (l 0) S
    have hStep : Works (dedupFrameStep l) 2 S (some (false, S)) := by
      let q : Bool → Program K Bool := fun done => if done then pure false else
        bind (splitFrame (l 0) (l 1) (l 2)) fun _ =>
          bind (bind (copy (l 0) (l 4) (l 10)) (fun _ => countFramedMatches (suffixCountLayout l)))
            fun _ => bind (empty (l 7)) (finishDedupPayload l)
      have h : Works (q true) 1 S (some (false, S)) := pure_run false S
      exact bind_some (q := q) hE h
    have hStore : setTwo S (l 0) (l 3) [] (S (l 3)) = S := by
      rw [setTwo, ← show S (l 0) = [] from hx, update_eq_self, update_eq_self]
    simpa only [List.dedup_nil, List.flatMap_nil, List.reverse_nil, List.nil_append,
      hStore, List.length_nil, zero_add, one_mul, dedupFrames, B] using (repeat_stop hStep).mono
        (show 2 ≤ B from by dsimp only [B]; omega)
  | cons w ws ih =>
    let T := dedupStepStore l S w ws
    have ht := dedupFrameStep_run l S w ws N hx hN he
    have t₀ : T (l 0) = ws.flatMap delimit := by
      simp [T, dedupStepStore, setTwo, ne (show (0 : Fin 11) ≠ 3 by decide)]
    have t₃ : T (l 3) = (if w ∈ ws then [] else (delimit w).reverse) ++ S (l 3) :=
      update_self _ _ _
    have tOther (i : Fin 11) (h0 : i ≠ 0) (h3 : i ≠ 3) : T (l i) = S (l i) := by
      simp only [T, dedupStepStore, setTwo, update_of_ne (ne h0), update_of_ne (ne h3)]
    have tReady : DedupReady l T := by
      refine ⟨(tOther 1 (by decide) (by decide)).trans he.1,
        (tOther 2 (by decide) (by decide)).trans he.2.1, ?_⟩
      intro i hi
      have h0 : i ≠ 0 := fun h => by
        subst i
        exact (by decide : ¬ 4 ≤ (0 : Fin 11).val) hi
      have h3 : i ≠ 3 := fun h => by
        subst i
        exact (by decide : ¬ 4 ≤ (3 : Fin 11).val) hi
      exact (tOther i h0 h3).trans (he.2.2 i hi)
    have tN : (T (l 0)).length ≤ N := by
      change S (l 0) = delimit w ++ ws.flatMap delimit at hx
      rw [hx, List.length_append] at hN
      rw [t₀]
      omega
    have htB : Works (dedupFrameStep l) B S (some (true, T)) := by
      apply ht.mono
      have hLen : (ws.flatMap delimit).length ≤ N := by rwa [t₀] at tN
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.add_le_add_right ((frameCount_le ws).trans hLen) 1)) _
    have hr := ih T t₀ tN tReady
    have hStore : setTwo T (l 0) (l 3) [] ((ws.dedup.flatMap delimit).reverse ++ T (l 3)) =
        setTwo S (l 0) (l 3) [] (((w :: ws).dedup.flatMap delimit).reverse ++ S (l 3)) := by
      have heq : ((w :: ws).dedup.flatMap delimit).reverse =
          (ws.dedup.flatMap delimit).reverse ++ (if w ∈ ws then [] else (delimit w).reverse) := by
        by_cases h : w ∈ ws
        · simp [List.dedup_cons_of_mem h, h]
        · simp [List.dedup_cons_of_notMem h, h]
      rw [t₃, heq, List.append_assoc]
      funext k
      by_cases h0 : k = l 0
      · subst k; simp [setTwo, ne (show (0 : Fin 11) ≠ 3 by decide)]
      by_cases h3 : k = l 3
      · subst k; simp [setTwo]
      simp only [setTwo, update_of_ne h0, update_of_ne h3, T, dedupStepStore]
    rw [hStore] at hr
    have h := repeat_more htB hr
    refine h.mono ?_
    change B + (ws.length + 1) * B ≤ (ws.length + 1 + 1) * B
    rw [show (ws.length + 1 + 1) * B = (ws.length + 1) * B + B from Nat.succ_mul _ _]
    omega

end Cslib.Complexity.PolynomialEncoding.StackWords
