/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCountedCosts
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingPrefixPipeline
import CSLibExt.Computability.CookLevin

/-!
# Scanning the ring sizes to write the complete sparse cost list

The ring-size cursor advances through the original variable order. At each ring the verified
bounded junction loop writes the selected port pairs and advances the two numbering offsets.
All other caller registers, including the edge accumulator, are preserved.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- Concatenate the exact local blocks in ring order.
def allRingCosts : ℕ → ℕ → List ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | _, _, [] => []
  | vb, eb, m :: ms => ringCostRows vb eb m ++ allRingCosts (vb + 3 * m) (eb + 5 * m) ms

-- The live invariant between rings, before the next size is loaded.
structure CostListReady (l : Fin 20 ↪ K) (S : Store K) (vb eb : ℕ)
    (ms : List ℕ) (W : ℕ) : Prop where
  vert : S (l 12) = cnt true vb
  edge : S (l 13) = cnt true eb
  one : S (l 4) = cnt true 1
  sizes : S (l 19) = ringCountsWord ms
  length_le : (S (l 19)).length ≤ W
  scratch : ∀ i : Fin 19, RingCostScratch i ∨ i = 14 ∨ i = 17 ∨ i = 18 →
    S (l (Fin.castLE (by decide) i)) = []

-- All unaffected registers remain exact, not just empty or bounded.
abbrev CostListOutside (l : Fin 20 ↪ K) (k : K) :=
  k ≠ l 11 ∧ k ≠ l 12 ∧ k ≠ l 13 ∧ k ≠ l 19

-- Local layout for the counted cost block.
def costListRingLayout (l : Fin 20 ↪ K) : Fin 19 ↪ K :=
  (Fin.castLEEmb (by decide : 19 ≤ 20)).trans l

-- A successful step consumes one ring-size frame, or stops at an empty cursor.
noncomputable def emitCostListStep (l : Fin 20 ↪ K) : Program K Bool :=
  bind (empty (l 19)) fun done => if done then pure false else
    bind (splitFrame (l 19) (l 14) (l 7)) fun _ =>
      bind (emitCountedRingCosts (costListRingLayout l)) (fun _ => pure true)

-- The complete sparse cost-word writer.
noncomputable def emitCostList (l : Fin 20 ↪ K) : Program K Unit := iterate (emitCostListStep l)

-- Bound one visit including the size-frame read.
def costListStepBound (N W : ℕ) : ℕ := W + countedRingCostsBound N N + 4

-- Run one nonempty step while restoring the invariant at exactly the next ring.
theorem emitCostListStep_cons_run (l : Fin 20 ↪ K) (S : Store K) (vb eb m N W : ℕ)
    (ms : List ℕ) (hr : CostListReady l S vb eb (m :: ms) W)
    (hv : vb ≤ N) (he : eb ≤ N) (hm : m ≤ N) :
    ∃ T, Works (emitCostListStep l) (costListStepBound N W) S (some (true, T)) ∧
      CostListReady l T (vb + 3 * m) (eb + 5 * m) ms W ∧
      T (l 11) = (bitEncode (ringCostRows vb eb m)).reverse ++ S (l 11) ∧
      (∀ k, CostListOutside l k → T k = S k) := by
  let p := costListRingLayout l
  let tail := ringCountsWord ms
  let A := update S (l 19) tail
  let B := update A (l 14) (cnt true m)
  let w := (bitEncode (ringCostRows vb eb m)).reverse ++ S (l 11)
  let T := setTwo (update A (l 11) w) (l 12) (l 13)
    (cnt true (vb + 3 * m)) (cnt true (eb + 5 * m))
  have ne {i j : Fin 20} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hSize : S (l 19) = delimit (cnt true m) ++ tail := hr.sizes
  have hWhole : (S (l 19)).length = 2 * (m + ms.sum) + (ms.length + 1) := by
    rw [hr.sizes, ringCountsWord_length, List.sum_cons, List.length_cons]
  have hNot : (S (l 19)).isEmpty = false := by
    cases e : S (l 19) with
    | nil => simp only [e, List.length_nil] at hWhole; omega
    | cons => rfl
  have hEmpty : Works (empty (l 19)) 1 S (some (false, S)) := by
    simpa only [hNot] using empty_run (l 19) S
  have h14 : S (l 14) = [] := hr.scratch 14 (by decide)
  have h7 : S (l 7) = [] := hr.scratch 7 (by decide)
  have hRead := splitFrame_run (l 19) (l 14) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) S h7
  have hUn : undelimit (S (l 19)) = some (cnt true m, tail) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr hSize
  have hSplit : Works (splitFrame (l 19) (l 14) (l 7)) ((S (l 19)).length + 2) S
      (some ((), B)) := by
    simpa only [hUn, Option.map_some, h14, List.append_nil, B, A, setTwo] using hRead
  have ha (i : Fin 19) : A (p i) = S (p i) := by
    have hne : ∀ i : Fin 19, (Fin.castLE (by decide : 19 ≤ 20) i) ≠ 19 := by decide
    exact update_of_ne (ne (hne i)) _ _
  have hb (i : Fin 19) (hi : i ≠ 14) : B (p i) = S (p i) := by
    have hne : (Fin.castLE (by decide : 19 ≤ 20) i) ≠ 14 := fun e =>
      hi (Fin.ext (congrArg (fun a : Fin 20 => a.val) e))
    exact (update_of_ne (ne hne) (cnt true m) A).trans (ha i)
  have hrRing : RingCostReady p B vb eb m := by
    refine ⟨(hb 12 (by decide)).trans hr.vert, (hb 13 (by decide)).trans hr.edge,
      update_self _ _ _, (hb 4 (by decide)).trans hr.one, ?_⟩
    intro i hi
    have hn : ∀ i : Fin 19, RingCostScratch i → i ≠ 14 := by decide
    exact (hb i (hn i hi)).trans (hr.scratch i (Or.inl hi))
  have hRing := emitCountedRingCosts_run p A vb eb m N hrRing hv he hm
    ((ha 14).trans h14) ((ha 17).trans (hr.scratch 17 (by decide)))
    ((ha 18).trans (hr.scratch 18 (by decide)))
  rw [ha 11] at hRing
  let next (done : Bool) : Program K Bool := if done then pure false else
    bind (splitFrame (l 19) (l 14) (l 7)) fun _ =>
      bind (emitCountedRingCosts p) (fun _ => pure true)
  have hNext : Works (next false) _ S (some (true, T)) :=
    bind_some (q := fun _ => bind (emitCountedRingCosts p) (fun _ => pure true)) hSplit
      (bind_some (q := fun _ => pure true) hRing (pure_run true T))
  have hBound : countedRingCostsBound m N ≤ countedRingCostsBound N N := by
    have h := Nat.mul_le_mul_right (costPositionBound N + 1) hm
    dsimp only [countedRingCostsBound]
    omega
  have hStep : Works (emitCostListStep l) (costListStepBound N W) S (some (true, T)) := by
    have h := hr.length_le
    exact (bind_some (q := next) hEmpty hNext).mono (by dsimp only [costListStepBound]; omega)
  have hFrame (k : K) (hk : CostListOutside l k) : T k = S k := by
    obtain ⟨h11, h12, h13, h19⟩ := hk
    simp only [T, A, setTwo, update_of_ne h11, update_of_ne h12, update_of_ne h13, update_of_ne h19]
  have hOutside (i : Fin 20) (h : i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 13 ∧ i ≠ 19) : T (l i) = S (l i) :=
    hFrame _ ⟨ne h.1, ne h.2.1, ne h.2.2.1, ne h.2.2.2⟩
  have hTail : T (l 19) = tail := by simp [T, A, setTwo]
  refine ⟨T, hStep, ⟨?_, update_self _ _ _, (hOutside 4 (by decide)).trans hr.one,
    hTail, ?_, ?_⟩, ?_, hFrame⟩
  · simp [T, setTwo]
  · rw [hTail, ringCountsWord_length]
    have h := hr.length_le
    omega
  · intro i hi
    have hn : ∀ i : Fin 19, RingCostScratch i ∨ i = 14 ∨ i = 17 ∨ i = 18 →
      let k := Fin.castLE (by decide : 19 ≤ 20) i
      k ≠ 11 ∧ k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 19 := by decide
    exact (hOutside _ (hn i hi)).trans (hr.scratch i hi)
  · simp [T, setTwo, w]

-- All rings emit their exact ordered costs within a uniform polynomial bound.
theorem emitCostList_run (l : Fin 20 ↪ K) (S : Store K) (vb eb N W : ℕ) (ms : List ℕ)
    (hr : CostListReady l S vb eb ms W) (hv : vb + 3 * ms.sum ≤ N)
    (he : eb + 5 * ms.sum ≤ N) :
    ∃ T, Works (emitCostList l) ((ms.length + 1) * costListStepBound N W) S (some ((), T)) ∧
      T (l 19) = [] ∧
      T (l 11) = (bitEncode (allRingCosts vb eb ms)).reverse ++ S (l 11) ∧
      (∀ k, CostListOutside l k → T k = S k) := by
  let B := costListStepBound N W
  induction ms generalizing S vb eb with
  | nil =>
    have he : S (l 19) = [] := hr.sizes
    have hc : Works (empty (l 19)) 1 S (some (true, S)) := by
      simpa only [he, List.isEmpty_nil] using empty_run (l 19) S
    let next (done : Bool) : Program K Bool := if done then pure false else
      bind (splitFrame (l 19) (l 14) (l 7)) fun _ =>
        bind (emitCountedRingCosts (costListRingLayout l)) (fun _ => pure true)
    have hs : Works (emitCostListStep l) 2 S (some (false, S)) :=
      bind_some (q := next) hc (pure_run false S)
    refine ⟨S, (repeat_stop hs).mono ?_, he, rfl, fun _ _ => rfl⟩
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
    dsimp only [costListStepBound]
    omega
  | cons m ms ih =>
    have hv' : vb + 3 * m + 3 * ms.sum ≤ N := by
      simpa only [List.sum_cons, Nat.mul_add, Nat.add_assoc] using hv
    have he' : eb + 5 * m + 5 * ms.sum ≤ N := by
      simpa only [List.sum_cons, Nat.mul_add, Nat.add_assoc] using he
    obtain ⟨A, hStep, hr', hA, hAFrame⟩ :=
      emitCostListStep_cons_run l S vb eb m N W ms hr (by omega) (by omega) (by omega)
    obtain ⟨T, hTail, hEnd, hT, hFrame⟩ := ih A (vb + 3 * m) (eb + 5 * m) hr' hv' he'
    refine ⟨T, (repeat_more hStep hTail).mono ?_, hEnd, ?_, ?_⟩
    · change B + (ms.length + 1) * B ≤ ((m :: ms).length + 1) * B
      simp only [List.length_cons, Nat.succ_mul]
      omega
    · simp only [allRingCosts, encodeCostRows_append, List.reverse_append, List.append_assoc]
      rw [← hA]
      exact hT
    · intro k hk
      exact (hFrame k hk).trans (hAFrame k hk)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
