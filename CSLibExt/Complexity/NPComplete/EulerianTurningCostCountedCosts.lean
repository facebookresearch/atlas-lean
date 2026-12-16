/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingCosts

/-!
# Advancing to the next ring in the cost pass

After printing a ring's costs, advance the vertex base by three per junction and the
edge base by five per junction. Reclaim the size and the loop's copy; all emitted cost
rows and caller stacks are preserved.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

-- Apply both offset advances while the size word is available.
noncomputable def advanceCostRing (l : Fin 19 ↪ K) : Program K Unit :=
  bind (scaleAddUnary (l 14) (l 12) (l 7) 3) fun _ =>
    bind (scaleAddUnary (l 14) (l 13) (l 7) 5) (fun _ => clearWords [l 14, l 17])

-- The two offsets advance and no loaded metadata survives.
theorem advanceCostRing_run (l : Fin 19 ↪ K) (S : Store K) (vb eb m : ℕ)
    (hv : S (l 12) = cnt true vb) (he : S (l 13) = cnt true eb)
    (h14 : S (l 14) = []) (h17 : S (l 17) = []) (h7 : S (l 7) = []) :
    Works (advanceCostRing l) (18 * m + 21)
      (setTwo S (l 14) (l 17) (cnt true m) (cnt true m))
      (some ((), setTwo S (l 12) (l 13) (cnt true (vb + 3 * m)) (cnt true (eb + 5 * m)))) := by
  let T := setTwo S (l 14) (l 17) (cnt true m) (cnt true m)
  let A := update T (l 12) (cnt true (3 * m + vb))
  let B := update A (l 13) (cnt true (5 * m + eb))
  have ne {i j : Fin 19} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have ht14 : T (l 14) = cnt true m := by simp [T, setTwo]
  have ht12 : T (l 12) = cnt true vb := by simp [T, setTwo, hv]
  have ht7 : T (l 7) = [] := by simp [T, setTwo, h7]
  have hA := scaleAddUnary_run (l 14) (l 12) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) 3 T m vb ht14 ht12 ht7
  have ha14 : A (l 14) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans ht14
  have ha13 : A (l 13) = cnt true eb := by simp [A, T, setTwo, he]
  have ha7 : A (l 7) = [] := (update_of_ne (ne (by decide)) _ _).trans ht7
  have hB := scaleAddUnary_run (l 14) (l 13) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) 5 A m eb ha14 ha13 ha7
  have hb14 : B (l 14) = cnt true m := (update_of_ne (ne (by decide)) _ _).trans ha14
  have hb17 : B (l 17) = cnt true m := by simp [B, A, T, setTwo]
  have hClear := clearWords_run [l 14, l 17] B
  have hTime : clearWordsBound [l 14, l 17] B = 2 * m + 3 := by
    simp [clearWordsBound, hb14, hb17, cnt]
    omega
  have hStore : clearWordsStore [l 14, l 17] B =
      setTwo S (l 12) (l 13) (cnt true (vb + 3 * m)) (cnt true (eb + 5 * m)) := by
    funext k
    by_cases h14' : k = l 14
    · subst k; simp [clearWordsStore, setTwo, h14]
    by_cases h17' : k = l 17
    · subst k; simp [clearWordsStore, setTwo, h17]
    by_cases h12 : k = l 12
    · subst k; simp [clearWordsStore, B, A, setTwo, Nat.add_comm vb]
    by_cases h13 : k = l 13
    · subst k; simp [clearWordsStore, B, setTwo, Nat.add_comm eb]
    simp [clearWordsStore, B, A, T, setTwo, h14', h17', h12, h13]
  rw [hTime, hStore] at hClear
  have h := bind_some (q := fun _ => bind (scaleAddUnary (l 14) (l 13) (l 7) 5)
    (fun _ => clearWords [l 14, l 17])) hA
      (bind_some (q := fun _ => clearWords [l 14, l 17]) hB hClear)
  exact h.mono (by omega)

-- Run the bounded cost loop on a copy of the loaded size, then reset both counts.
noncomputable def emitCountedRingCosts (l : Fin 19 ↪ K) : Program K Unit :=
  bind (copy (l 14) (l 17) (l 7)) fun _ =>
    bind (emitRingCosts l) (fun _ => advanceCostRing l)

-- Bound the copy, ring loop and index advances together.
def countedRingCostsBound (m N : ℕ) : ℕ := m * (costPositionBound N + 1) + 21 * m + 25

-- The pass changes only the two offsets and the exact reverse cost word.
theorem emitCountedRingCosts_run (l : Fin 19 ↪ K) (S : Store K) (vb eb m N : ℕ)
    (hr : RingCostReady l (update S (l 14) (cnt true m)) vb eb m)
    (hv : vb ≤ N) (he : eb ≤ N) (hm : m ≤ N)
    (h14 : S (l 14) = []) (h17 : S (l 17) = []) (h18 : S (l 18) = []) :
    Works (emitCountedRingCosts l) (countedRingCostsBound m N) (update S (l 14) (cnt true m))
      (some ((), setTwo (update S (l 11) ((bitEncode (ringCostRows vb eb m)).reverse ++ S (l 11)))
        (l 12) (l 13) (cnt true (vb + 3 * m)) (cnt true (eb + 5 * m)))) := by
  let A := update S (l 14) (cnt true m)
  let B := update A (l 17) (cnt true m)
  let w := (bitEncode (ringCostRows vb eb m)).reverse ++ S (l 11)
  let T := update B (l 11) w
  let U := update S (l 11) w
  have ne {i j : Fin 19} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have ha (i : Fin 19) (hi : i ≠ 14) : A (l i) = S (l i) := update_of_ne (ne hi) _ _
  have hb (i : Fin 19) (hi : i ≠ 17) : B (l i) = A (l i) := update_of_ne (ne hi) _ _
  have ha7 : A (l 7) = [] := hr.scratch 7 (by decide)
  have hCopy := addUnary_run (l 14) (l 17) (l 7) (ne (by decide)) (ne (by decide))
    (ne (by decide)) A m 0 hr.sizeWord ((ha 17 (by decide)).trans h17) ha7
  rw [Nat.add_zero] at hCopy
  have hrB : RingCostReady l B vb eb m := by
    refine ⟨(hb 12 (by decide)).trans hr.vertexBase, (hb 13 (by decide)).trans hr.edgeBase,
      (hb 14 (by decide)).trans hr.sizeWord, (hb 4 (by decide)).trans hr.oneWord, ?_⟩
    intro i hi
    have hne : ∀ i : Fin 19, RingCostScratch i → i ≠ 17 := by decide
    exact (hb i (hne i hi)).trans (hr.scratch i hi)
  have hRing := emitRingCosts_run l B vb eb m N hrB hv he hm (update_self _ _ _)
    ((hb 18 (by decide)).trans ((ha 18 (by decide)).trans h18))
  have hOut : B (l 11) = S (l 11) := (hb 11 (by decide)).trans (ha 11 (by decide))
  rw [hOut] at hRing
  have hT : T = setTwo U (l 14) (l 17) (cnt true m) (cnt true m) := by
    simp only [T, U, B, A, setTwo]
    rw [update_comm (ne (show (17 : Fin 19) ≠ 11 by decide)),
      update_comm (ne (show (14 : Fin 19) ≠ 11 by decide))]
  have hU (i : Fin 19) (hi : i ≠ 11) : U (l i) = S (l i) := update_of_ne (ne hi) _ _
  have hAdvance := advanceCostRing_run l U vb eb m
    ((hU 12 (by decide)).trans ((ha 12 (by decide)).symm.trans hr.vertexBase))
    ((hU 13 (by decide)).trans ((ha 13 (by decide)).symm.trans hr.edgeBase))
    ((hU 14 (by decide)).trans h14) ((hU 17 (by decide)).trans h17)
    ((hU 7 (by decide)).trans ((ha 7 (by decide)).symm.trans ha7))
  rw [← hT] at hAdvance
  have h := bind_some (q := fun _ => bind (emitRingCosts l) (fun _ => advanceCostRing l))
    hCopy (bind_some (q := fun _ => advanceCostRing l) hRing hAdvance)
  exact h.mono (by dsimp only [countedRingCostsBound]; omega)

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
