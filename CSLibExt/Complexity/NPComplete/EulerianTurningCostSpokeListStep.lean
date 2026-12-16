/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCountedSpokes
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingPrefixPipeline
import CSLibExt.Computability.CookLevin

/-!
# The complete traversal of possible apex spokes

Consume a copy of the framed size list. At each ring, retain only the original slots that do
not belong to clauses. Both the terminal label and the global position in the retained list
are computed by bounded loops. The read-only clause table is preserved across all rings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- The retained terminals, in the order used by the ring-size scan.
def allSpokeLabels (rows : List (List Bool)) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | base, m :: ms => spokeRingFree rows base m m ++ allSpokeLabels rows (base + 3 * m) ms

-- The filter cannot increase the number of slots in the remaining rings.
theorem allSpokeLabels_length_le (rows : List (List Bool)) (base : ℕ) (ms : List ℕ) :
    (allSpokeLabels rows base ms).length ≤ 2 * ms.sum := by
  induction ms generalizing base with
  | nil => rfl
  | cons m ms ih =>
    have h := spokeRingFree_length_le rows base m m
    have h' := ih (base + 3 * m)
    simp only [allSpokeLabels, List.length_append, List.sum_cons, Nat.mul_add]
    omega

-- Registers reclaimed after each ring, including the count and its copy.
abbrev SpokeListScratch (i : Fin 20) := i = 0 ∨ i = 1 ∨ (7 ≤ i.val ∧ i.val < 19)

-- Neither the table nor the input base is consumed by the ring scanner.
structure SpokeListReady (l : Fin 20 ↪ K) (S : Store K) (rows : List (List Bool))
    (sizes : List ℕ) (base total j L W : ℕ) : Prop where
  baseWord : S (l 2) = cnt true base
  totalWord : S (l 3) = cnt true total
  wireWord : S (l 4) = cnt true j
  tableWord : S (l 5) = rows.flatMap delimit
  tableBound : (S (l 5)).length ≤ L
  sizeWord : S (l 19) = ringCountsWord sizes
  sizeBound : (S (l 19)).length ≤ W
  scratch : ∀ i : Fin 20, SpokeListScratch i → S (l i) = []

-- The first nineteen registers hold the inner ring visit.
def spokeListRingLayout (l : Fin 20 ↪ K) : Fin 19 ↪ K :=
  (Fin.castLEEmb (by decide : 19 ≤ 20)).trans l

-- Read the next generated size or stop without changing the outputs.
noncomputable def emitSpokeListStep (l : Fin 20 ↪ K) : Program K Bool :=
  bind (empty (l 19)) fun done => if done then pure false else
    bind (splitFrame (l 19) (l 1) (l 0)) fun _ =>
      bind (emitCountedSpokes (spokeListRingLayout l)) (fun _ => pure true)

-- The loop produces the complete spoke block.
noncomputable def emitSpokeList (l : Fin 20 ↪ K) : Program K Unit := iterate (emitSpokeListStep l)

-- Bound a complete visit including its suffix read and loop test.
def spokeListStepBound (N L W : ℕ) : ℕ := W + countedSpokesBound N N L + 4

-- The frame outside the base, cursor, wire count and edge accumulator.
abbrev SpokeListOutside (l : Fin 20 ↪ K) (k : K) :=
  k ≠ l 2 ∧ k ≠ l 4 ∧ k ≠ l 6 ∧ k ≠ l 19

-- One ordinary step selects the next ring and restores the loop invariant.
theorem emitSpokeListStep_cons_run (l : Fin 20 ↪ K) (S : Store K) (rows : List (List Bool))
    (m : ℕ) (ms : List ℕ) (base total j N L W : ℕ)
    (hr : SpokeListReady l S rows (m :: ms) base total j L W)
    (hb : base ≤ N) (ht : total ≤ N) (hN : j + 2 * m ≤ N) :
    let vs := spokeRingFree rows base m m
    ∃ T, Works (emitSpokeListStep l) (spokeListStepBound N L W) S (some (true, T)) ∧
      SpokeListReady l T rows ms (base + 3 * m) total (j + vs.length) L W ∧
      T (l 6) = (bitEncode (spokeRowsFrom total j vs)).reverse ++ S (l 6) ∧
      (∀ k, SpokeListOutside l k → T k = S k) := by
  let p := spokeListRingLayout l
  let tail := ringCountsWord ms
  let vs := spokeRingFree rows base m m
  let w := (bitEncode (spokeRowsFrom total j vs)).reverse ++ S (l 6)
  let A := update S (l 19) tail
  let B := update A (l 1) (cnt true m)
  let T := update (setTwo A (l 6) (l 4) w (cnt true (j + vs.length)))
    (l 2) (cnt true (base + 3 * m))
  have ne {i k : Fin 20} (h : i ≠ k) : l i ≠ l k := fun e => h (l.injective e)
  have h₀ := hr.scratch 0 (by decide)
  have h₁ := hr.scratch 1 (by decide)
  have hSize : S (l 19) = delimit (cnt true m) ++ tail := hr.sizeWord
  have hWhole : (S (l 19)).length = 2 * (m + ms.sum) + (ms.length + 1) := by
    rw [hr.sizeWord, ringCountsWord_length, List.sum_cons, List.length_cons]
  have hNot : (S (l 19)).isEmpty = false := by
    cases e : S (l 19) with
    | nil => simp only [e, List.length_nil] at hWhole; omega
    | cons => rfl
  have hEmpty : Works (empty (l 19)) 1 S (some (false, S)) := by
    simpa only [hNot] using empty_run (l 19) S
  have hRead := splitFrame_run (l 19) (l 1) (l 0) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S h₀
  have hUn : undelimit (S (l 19)) = some (cnt true m, tail) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr hSize
  have hSplit : Works (splitFrame (l 19) (l 1) (l 0)) ((S (l 19)).length + 2) S
      (some ((), B)) := by
    simpa only [hUn, Option.map_some, h₁, List.append_nil, B, A, setTwo] using hRead
  have ha (i : Fin 20) (hi : i ≠ 19) : A (l i) = S (l i) := update_of_ne (ne hi) _ _
  have hbr (i : Fin 20) (hi : i ≠ 1) (hi' : i ≠ 19) : B (l i) = S (l i) :=
    (update_of_ne (ne hi) _ _).trans (ha i hi')
  have hKeep (i : Fin 19) (hi : 7 ≤ i.val) : B (p i) = [] := by
    let t := Fin.castLE (by decide : 19 ≤ 20) i
    have h0 : t ≠ 1 := fun e => by have h := congrArg Fin.val e; change i.val = 1 at h; omega
    have h19 : t ≠ 19 := fun e => by
      have h := congrArg Fin.val e
      have := i.isLt
      change i.val = 19 at h
      omega
    exact (hbr t h0 h19).trans (hr.scratch t (Or.inr (Or.inr ⟨hi, i.isLt⟩)))
  have hrTable : B (p 5) = S (l 5) := hbr 5 (by decide) (by decide)
  have hrRing : SpokeRingRegisters p B rows m base total L :=
    ⟨update_self _ _ _, (hbr 2 (by decide) (by decide)).trans hr.baseWord,
      (hbr 3 (by decide) (by decide)).trans hr.totalWord, hrTable.trans hr.tableWord,
      hrTable ▸ hr.tableBound, fun i hi _ => hKeep i hi⟩
  have hRun := emitCountedSpokes_run p A rows base total j m N L hrRing hb ht hN
    ((ha 0 (by decide)).trans h₀) ((ha 1 (by decide)).trans h₁)
    ((ha 4 (by decide)).trans hr.wireWord)
    ((ha 16 (by decide)).trans (hr.scratch 16 (by decide)))
    ((ha 17 (by decide)).trans (hr.scratch 17 (by decide)))
    ((ha 18 (by decide)).trans (hr.scratch 18 (by decide)))
  dsimp only at hRun
  have ha₆ : A (p 6) = S (l 6) := ha 6 (by decide)
  rw [ha₆] at hRun
  let next (done : Bool) : Program K Bool := if done then pure false else
    bind (splitFrame (l 19) (l 1) (l 0)) fun _ => bind (emitCountedSpokes p) (fun _ => pure true)
  have hNext : Works (next false) _ S (some (true, T)) :=
    bind_some (q := fun _ => bind (emitCountedSpokes p) (fun _ => pure true)) hSplit
      (bind_some (q := fun _ => pure true) hRun (pure_run true T))
  have hBound : countedSpokesBound m N L ≤ countedSpokesBound N N L := by
    have hm : m ≤ N := by omega
    have hp := Nat.mul_le_mul_right (spokePairBound N L + 1) hm
    dsimp only [countedSpokesBound]
    omega
  have hStep := (bind_some (q := next) hEmpty hNext).mono
    (show _ ≤ spokeListStepBound N L W by
      have h := hr.sizeBound
      dsimp only [spokeListStepBound]
      omega)
  have hFrame (k : K) (hk : SpokeListOutside l k) : T k = S k := by
    obtain ⟨h2, h4, h6, h19⟩ := hk
    simp only [T, A, setTwo, update_of_ne h2, update_of_ne h4, update_of_ne h6, update_of_ne h19]
  have hSome (i : Fin 20) (h : i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 19) : T (l i) = S (l i) :=
    hFrame _ ⟨ne h.1, ne h.2.1, ne h.2.2.1, ne h.2.2.2⟩
  have hf₁₉ : T (l 19) = tail := by simp [T, A, setTwo]
  refine ⟨T, hStep, ?_, ?_, hFrame⟩
  · refine ⟨update_self _ _ _, (hSome 3 (by decide)).trans hr.totalWord, ?_,
      (hSome 5 (by decide)).trans hr.tableWord, ?_, hf₁₉, ?_, ?_⟩
    · simp [T, setTwo, vs]
    · rw [hSome 5 (by decide)]
      exact hr.tableBound
    · rw [hf₁₉, ringCountsWord_length]
      have h := hr.sizeBound
      omega
    · intro i hi
      have h : ∀ i : Fin 20, SpokeListScratch i → i ≠ 2 ∧ i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 19 := by decide
      exact (hSome i (h i hi)).trans (hr.scratch i hi)
  · simp [T, setTwo, w, vs]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
