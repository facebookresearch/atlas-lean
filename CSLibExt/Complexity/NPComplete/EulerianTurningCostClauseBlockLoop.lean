/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostClauseBlockMachine
import CSLibExt.Complexity.NPComplete.EulerianTurningCostRailLoop

/-!
# Emitting all clause edges in canonical traversal order

The stream has six unary fields for each prepared triangle. Process one block at a time, in
formula order, and append its three edge rows. The unread word shrinks and the workspace is
restored at every boundary. No output row is deduplicated or reoriented.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The complete flattened input word with six frames per prepared triangle. -/
def clauseBlocksWord (blocks : List (Fin 6 → ℕ)) : List Bool :=
  (blocks.flatMap clauseInputPayloads).flatMap delimit

/-- The clause edges in clause order, then corner order. -/
def clauseBlocksRows (blocks : List (Fin 6 → ℕ)) : List (ℕ × ℕ) := blocks.flatMap clauseEdgeRows

/-- One successful pass reads six unary label fields, or stops on an empty stream. -/
noncomputable def emitClauseBlocksStep (l : Fin 13 ↪ K) : Program K Bool :=
  bind (empty (l 0)) fun done =>
    if done then pure false else bind (emitClauseBlock l) (fun _ => pure true)

/-- The complete clause-edge list emitter. -/
noncomputable def emitClauseBlocks (l : Fin 13 ↪ K) : Program K Unit :=
  iterate (emitClauseBlocksStep l)

/-- An actual bounded run produces the canonical clause edge-list word and restores scratch. -/
theorem emitClauseBlocks_run (l : Fin 13 ↪ K) (S : Store K) (blocks : List (Fin 6 → ℕ))
    (L G : ℕ) (hG : ∀ b ∈ blocks, ∀ j, b j ≤ G) (hx : S (l 0) = clauseBlocksWord blocks)
    (hL : (S (l 0)).length ≤ L) (he : ∀ i : Fin 13, 1 ≤ i.val → i.val < 12 → S (l i) = []) :
    Works (emitClauseBlocks l) ((blocks.length + 1) * (clauseBlockBound L G + 2)) S
      (some ((), setTwo S (l 0) (l 12) []
        ((bitEncode (clauseBlocksRows blocks)).reverse ++ S (l 12)))) := by
  let B := clauseBlockBound L G + 2
  let q (done : Bool) : Program K Bool := if done then pure false else
    bind (emitClauseBlock l) (fun _ => pure true)
  have ne {i j : Fin 13} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  induction blocks generalizing S with
  | nil =>
    have hx' : S (l 0) = [] := hx
    have hE : Works (empty (l 0)) 1 S (some (true, S)) := by simpa [hx'] using empty_run (l 0) S
    have hQ : Works (q true) 1 S (some (false, S)) := pure_run false S
    have h : Works (emitClauseBlocksStep l) 2 S (some (false, S)) := bind_some (q := q) hE hQ
    have hStore : setTwo S (l 0) (l 12) [] (S (l 12)) = S := by
      rw [setTwo, ← hx', update_eq_self, update_eq_self]
    have hWord : (bitEncode (clauseBlocksRows [])).reverse = [] := rfl
    rw [hWord, List.nil_append, hStore]
    have hw := (repeat_stop h).mono (show 2 ≤ B from by dsimp only [B]; omega)
    simpa only [List.length_nil, Nat.zero_add, Nat.one_mul, B, emitClauseBlocks] using hw
  | cons z zs ih =>
    let w := (bitEncode (clauseEdgeRows z)).reverse
    let T := setTwo S (l 0) (l 12) (clauseBlocksWord zs) (w ++ S (l 12))
    have hx' : S (l 0) = (clauseInputPayloads z).flatMap delimit ++ clauseBlocksWord zs := by
      simpa only [clauseBlocksWord, List.flatMap_cons, List.flatMap_append] using hx
    have hNonempty : (S (l 0)).isEmpty = false := by
      rw [hx']
      have hfirst : 0 < (delimit (MetaMathlibExt.TM2Program.cnt true (z 0))).length := by
        rw [length_delimit]
        omega
      unfold clauseInputPayloads
      simp only [List.flatMap_cons, List.append_assoc]
      cases hh : delimit (MetaMathlibExt.TM2Program.cnt true (z 0)) with
      | nil => simp [hh] at hfirst
      | cons a as => rfl
    have hE : Works (empty (l 0)) 1 S (some (false, S)) := by
      simpa only [hNonempty] using empty_run (l 0) S
    have hBlock := emitClauseBlock_run l S z (zs.flatMap clauseInputPayloads) L G
      (hG z List.mem_cons_self) hx hL he
    have hQ : Works (q false) (clauseBlockBound L G + 1) S (some (true, T)) :=
      bind_some (q := fun _ => pure true) hBlock (pure_run true T)
    have hStep : Works (emitClauseBlocksStep l) B S (some (true, T)) :=
      (bind_some (q := q) hE hQ).mono (by dsimp only [B]; omega)
    have ht₀ : T (l 0) = clauseBlocksWord zs := by simp [T, setTwo]
    have htL : (T (l 0)).length ≤ L := by
      rw [ht₀]
      rw [hx', List.length_append] at hL
      omega
    have htWork (i : Fin 13) (hi : 1 ≤ i.val) (hj : i.val < 12) : T (l i) = [] := by
      have hn (j : Fin 13) (h : j.val = 0 ∨ j.val = 12) : i ≠ j := by
        intro e
        have hh := congrArg Fin.val e
        omega
      simp only [T, setTwo, update_of_ne (ne (hn 0 (by decide))),
        update_of_ne (ne (hn 12 (by decide)))]
      exact he i hi hj
    have hRest := ih T (fun b hb => hG b (List.mem_cons_of_mem _ hb)) ht₀ htL htWork
    have ht₁₂ : T (l 12) = w ++ S (l 12) := update_self _ _ _
    have hOut : setTwo T (l 0) (l 12) [] ((bitEncode (clauseBlocksRows zs)).reverse ++ T (l 12)) =
        setTwo S (l 0) (l 12) []
          ((bitEncode (clauseBlocksRows (z :: zs))).reverse ++ S (l 12)) := by
      rw [ht₁₂]
      simp only [clauseBlocksRows, List.flatMap_cons, encodeEdgeRows_append, List.reverse_append,
        List.append_assoc, w]
      funext k
      by_cases h0 : k = l 0
      · subst k; simp [setTwo]
      by_cases h12 : k = l 12
      · subst k; simp [setTwo]
      simp only [T, setTwo, update_of_ne h0, update_of_ne h12]
    rw [hOut] at hRest
    refine (repeat_more hStep hRest).mono ?_
    change B + (zs.length + 1) * B ≤ (zs.length + 1 + 1) * B
    rw [Nat.succ_mul (zs.length + 1) B, Nat.add_comm B]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
