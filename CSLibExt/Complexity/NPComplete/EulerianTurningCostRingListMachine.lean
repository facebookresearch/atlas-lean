/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostCountedRingMachine
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrames
import CSLibExt.Computability.CookLevin

/-!
# Emitting the edge blocks of all variable rings

Read the framed unary size table in order. The running vertex number is advanced by each
ring's vertex count. The resulting blocks use consecutive, nonoverlapping labels, and the
polynomial traversal runs on the generated counts rather than raw variable values.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The forward framed unary size list. -/
def ringCountsWord (sizes : List ℕ) : List Bool :=
  sizes.flatMap fun m => delimit (cnt true m)

/-- Flatten the local edge blocks in the same order as their vertex offsets are assigned. -/
def allRingRows (b : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => []
  | m :: ms => ringRows b m ++ allRingRows (b + 3 * m) ms

/-- Visit the next unary frame, or stop when the table is exhausted. -/
noncomputable def emitRingListStep (l : Fin 13 ↪ K) : Program K Bool :=
  bind (empty (l 0)) fun done =>
    if done then pure false else
      bind (splitFrame (l 0) (l 1) (l 2)) fun _ =>
        bind (emitCountedRing l) (fun _ => pure true)

/-- The complete ring-edge pass. -/
noncomputable def emitRingList (l : Fin 13 ↪ K) : Program K Unit := iterate (emitRingListStep l)

/-- A uniform step bound for the driver, including framing a variable-size current payload. -/
def ringListStepBound (N L : ℕ) : ℕ := L + countedRingBound N + 4

/-- A whole variable-ring traversal writes exactly its edge list, preserves all other caller
registers, and returns the vertex offset just past the end of all rings. -/
theorem emitRingList_run (l : Fin 13 ↪ K) (S : Store K) (sizes : List ℕ) (b N L : ℕ)
    (h₀ : S (l 0) = ringCountsWord sizes) (hL : (S (l 0)).length ≤ L)
    (hN : b + 3 * sizes.sum ≤ N) (hb : S (l 4) = cnt true b)
    (hs : S (l 2) = []) (he : CountedRingReady l S) :
    Works (emitRingList l) ((sizes.length + 1) * ringListStepBound N L) S
      (some ((), setTwo (update S (l 0) []) (l 4) (l 12) (cnt true (b + 3 * sizes.sum))
        ((bitEncode (allRingRows b sizes)).reverse ++ S (l 12)))) := by
  let B := ringListStepBound N L
  have ne {i j : Fin 13} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  let next (done : Bool) : Program K Bool := if done then pure false else
    bind (splitFrame (l 0) (l 1) (l 2)) fun _ => bind (emitCountedRing l) (fun _ => pure true)
  induction sizes generalizing S b with
  | nil =>
    have hS₀ : S (l 0) = [] := h₀
    have hc : Works (empty (l 0)) 1 S (some (true, S)) := by
      simpa only [hS₀, List.isEmpty_nil] using empty_run (l 0) S
    have ht : Works (next true) 1 S (some (false, S)) := pure_run false S
    have hStep : Works (emitRingListStep l) 2 S (some (false, S)) := bind_some (q := next) hc ht
    have hT : setTwo (update S (l 0) []) (l 4) (l 12) (cnt true (b + 3 * ([] : List ℕ).sum))
        ((bitEncode (allRingRows b [])).reverse ++ S (l 12)) = S := by
      simp only [List.sum_nil, Nat.mul_zero, Nat.add_zero, allRingRows, setTwo]
      change update (update (update S (l 0) []) (l 4) (cnt true b)) (l 12) (S (l 12)) = S
      rw [← hS₀, update_eq_self, ← hb, update_eq_self, update_eq_self]
    rw [hT]
    have h := repeat_stop hStep
    exact h.mono (by change 2 ≤ 1 * B; dsimp only [B, ringListStepBound]; omega)
  | cons m ms ih =>
    let w := ringCountsWord ms
    let A := update S (l 0) w
    let T := update A (l 1) (cnt true m)
    let U := setTwo A (l 4) (l 12) (cnt true (b + 3 * m))
      ((bitEncode (ringRows b m)).reverse ++ A (l 12))
    have h₀' : S (l 0) = delimit (cnt true m) ++ w := h₀
    have hNot : (S (l 0)).isEmpty = false := by
      rw [h₀']
      have h : 0 < (delimit (cnt true m)).length := by rw [length_delimit]; omega
      cases h' : delimit (cnt true m) with
      | nil => simp [h'] at h
      | cons x xs => rfl
    have hEmpty : Works (empty (l 0)) 1 S (some (false, S)) := by
      simpa only [hNot] using empty_run (l 0) S
    have hsplit := splitFrame_run (l 0) (l 1) (l 2)
      (ne (by decide)) (ne (by decide)) (ne (by decide)) S hs
    have hUnframe : undelimit (S (l 0)) = some (cnt true m, w) :=
      (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr h₀'
    have hRead : Works (splitFrame (l 0) (l 1) (l 2)) ((S (l 0)).length + 2) S (some ((), T)) := by
      simpa only [hUnframe, Option.map_some, he.1, List.append_nil, T, A, setTwo] using hsplit
    have hA (i : Fin 13) (hi : i ≠ 0) : A (l i) = S (l i) := update_of_ne (ne hi) _ _
    have hHigh (i : Fin 13) (hi : 5 ≤ i.val) (hj : i.val < 12) :
        i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 12 := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; have hh := congrArg Fin.val h; omega)
    have hReady : CountedRingReady l A :=
      ⟨(hA 1 (by decide)).trans he.1, (hA 3 (by decide)).trans he.2.1, fun j hj hk =>
        (hA j (hHigh j hj hk).1).trans (he.2.2 j hj hk)⟩
    have hN' : b + 3 * m + 3 * ms.sum ≤ N := by
      simp only [List.sum_cons, Nat.mul_add] at hN
      omega
    have hRing := emitCountedRing_run l A b m N (by omega) ((hA 4 (by decide)).trans hb) hReady
    have hPrepare := bind_some (q := fun _ => pure true) hRing (pure_run true U)
    have hStep : Works (emitRingListStep l) B S (some (true, U)) := by
      have hNext : Works (next false) _ S (some (true, U)) :=
        bind_some (q := fun _ => bind (emitCountedRing l) (fun _ => pure true)) hRead hPrepare
      refine (bind_some (q := next) hEmpty hNext).mono ?_
      dsimp only [B, ringListStepBound]
      omega
    have hU (i : Fin 13) (h4 : i ≠ 4) (h12 : i ≠ 12) : U (l i) = A (l i) := by
      simp only [U, setTwo, update_of_ne (ne h4), update_of_ne (ne h12)]
    have hu₀ : U (l 0) = w := (hU 0 (by decide) (by decide)).trans (update_self _ _ _)
    have huLen : (U (l 0)).length ≤ L := by
      rw [hu₀]
      rw [h₀', List.length_append] at hL
      omega
    have hun : CountedRingReady l U := by
      refine ⟨(hU 1 (by decide) (by decide)).trans hReady.1,
        (hU 3 (by decide) (by decide)).trans hReady.2.1, ?_⟩
      intro j hj hk
      exact (hU j (hHigh j hj hk).2.1 (hHigh j hj hk).2.2).trans (hReady.2.2 j hj hk)
    have hub : U (l 4) = cnt true (b + 3 * m) := by simp [U, setTwo]
    have hut : U (l 2) = [] := (hU 2 (by decide) (by decide)).trans ((hA 2 (by decide)).trans hs)
    have hRest := ih U (b + 3 * m) hu₀ huLen hN' hub hut hun
    have hOut₁ : U (l 12) = (bitEncode (ringRows b m)).reverse ++ S (l 12) := by
      simp [U, setTwo, hA 12 (by decide)]
    have hOut₂ : setTwo (update U (l 0) []) (l 4) (l 12)
        (cnt true (b + 3 * m + 3 * ms.sum))
        ((bitEncode (allRingRows (b + 3 * m) ms)).reverse ++ U (l 12)) =
      setTwo (update S (l 0) []) (l 4) (l 12) (cnt true (b + 3 * (m :: ms).sum))
        ((bitEncode (allRingRows b (m :: ms))).reverse ++ S (l 12)) := by
      have hn : b + 3 * m + 3 * ms.sum = b + 3 * (m :: ms).sum := by
        simp [Nat.mul_add, Nat.add_assoc]
      rw [hOut₁, hn, allRingRows, encodeEdgeRows_append, List.reverse_append, List.append_assoc]
      funext k
      by_cases hk₀ : k = l 0
      · subst k; simp [setTwo]
      by_cases hk₄ : k = l 4
      · subst k; simp [setTwo]
      by_cases hk₁₂ : k = l 12
      · subst k; simp [setTwo]
      simp only [U, A, setTwo, update_of_ne hk₀, update_of_ne hk₄, update_of_ne hk₁₂]
    rw [hOut₂] at hRest
    have h := repeat_more hStep hRest
    refine h.mono ?_
    change B + (ms.length + 1) * B ≤ (ms.length + 1 + 1) * B
    rw [Nat.succ_mul (ms.length + 1) B, Nat.add_comm B]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
