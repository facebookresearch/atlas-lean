/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSpokePairRun
import CSLibExt.Complexity.NPComplete.EulerianTurningCostRingListMachine

/-!
# The complete spoke traversal within one ring

Visit all `2*m` slots in increasing original order. The invariant counts only available
predecessors, preserving the input endpoint offset across successive rings. The runtime charges
every tested slot and writes only the corresponding confirmed free-terminal rows.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The free terminal labels of the first `k` pairs of a ring. -/
def spokeRingFree (rows : List (List Bool)) (base m k : ℕ) : List ℕ :=
  (List.range k).flatMap (spokePairFree rows base m)

/-- Extend an available-terminal prefix with exactly the next pair's available slots. -/
theorem spokeRingFree_succ (rows : List (List Bool)) (base m k : ℕ) :
    spokeRingFree rows base m (k + 1) = spokeRingFree rows base m k ++
      spokePairFree rows base m k := by
  simp only [spokeRingFree, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]

/-- At most two free slots are selected per iteration, including the unselected cases. -/
theorem spokeRingFree_length_le (rows : List (List Bool)) (base m k : ℕ) :
    (spokeRingFree rows base m k).length ≤ 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : (spokePairFree rows base m k).length ≤ 2 := List.length_filter_le _ _
    rw [spokeRingFree_succ, List.length_append]
    omega

/-- Concatenating label blocks shifts exactly by the number of previously emitted spokes. -/
theorem spokeRowsFrom_append (b j : ℕ) (xs ys : List ℕ) :
    spokeRowsFrom b j (xs ++ ys) =
      spokeRowsFrom b j xs ++ spokeRowsFrom b (j + xs.length) ys := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, spokeRowsFrom, List.length_cons, ih]
    have h : j + 1 + xs.length = j + (xs.length + 1) := by omega
    rw [h]

/-- The temporary loop count at 16 is restored by `forUnary`. -/
noncomputable def emitSpokeRing (l : Fin 19 ↪ K) : Program K Unit :=
  forUnary (l 16) (l 17) (emitSpokePair l)

/-- The exact ring-level output with a bound in the generated label and table sizes. -/
theorem emitSpokeRing_run (l : Fin 19 ↪ K) (S : Store K) (rows : List (List Bool))
    (base total j m N L : ℕ) (h : SpokeRingRegisters l S rows m base total L)
    (hb : base ≤ N) (ht : total ≤ N) (hN : j + 2 * m ≤ N)
    (h₀ : S (l 0) = []) (h₄ : S (l 4) = cnt true j) (h₁₆ : S (l 16) = cnt true m)
    (h₁₇ : S (l 17) = []) (h₁₈ : S (l 18) = []) :
    let vs := spokeRingFree rows base m m
    Works (emitSpokeRing l) (m * (spokePairBound N L + 1) + m + 2) S
      (some ((), setTwo S (l 6) (l 4) ((bitEncode (spokeRowsFrom total j vs)).reverse ++ S (l 6))
        (cnt true (j + vs.length)))) := by
  let vs (i : ℕ) := spokeRingFree rows base m i
  let w (i : ℕ) := (bitEncode (spokeRowsFrom total j (vs i))).reverse ++ S (l 6)
  let state (i : ℕ) := setTwo S (l 6) (l 4) (w i) (cnt true (j + (vs i).length))
  let P (i : ℕ) (T : Store K) := ∀ k, k ≠ l 16 → k ≠ l 17 → T k = state i k
  have ne {a b : Fin 19} (h : a ≠ b) : l a ≠ l b := fun e => h (l.injective e)
  have hMono (i : ℕ) (A T : Store K) (hf : ∀ k, k ≠ l 16 → k ≠ l 17 → T k = A k) :
      P i A → P i T := fun ha k h₁ h₂ => (hf k h₁ h₂).trans (ha k h₁ h₂)
  have hState (i : ℕ) (k : K) (h4 : k ≠ l 4) (h6 : k ≠ l 6) : state i k = S k := by
    simp only [state, setTwo, update_of_ne h4, update_of_ne h6]
  have hBody (i : ℕ) (hi : i < m) (T : Store K) (_ : T (l 16) = cnt true (m - 1 - i))
      (hDone : T (l 17) = cnt true (i + 1)) (hP : P i T) :
      ∃ U, Works (emitSpokePair l) (spokePairBound N L) T (some ((), U)) ∧
        U (l 16) = T (l 16) ∧ U (l 17) = T (l 17) ∧ P (i + 1) U := by
    let n := j + (vs i).length
    let next := spokePairFree rows base m i
    let W := (bitEncode (spokeRowsFrom total n next)).reverse ++ T (l 6)
    let U := setTwo T (l 6) (l 4) W (cnt true (n + next.length))
    have hOther (k : Fin 19) (h4 : k ≠ 4) (h6 : k ≠ 6) (ha : k ≠ 16) (hb : k ≠ 17) :
        T (l k) = S (l k) := (hP _ (ne ha) (ne hb)).trans (hState _ _ (ne h4) (ne h6))
    have hT : SpokeRingRegisters l T rows m base total L := by
      apply h.frame
      intro a ha
      have hh : ∀ a : Fin 19, a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 5 ∨
          (7 ≤ a.val ∧ a.val < 16) → a ≠ 4 ∧ a ≠ 6 ∧ a ≠ 16 ∧ a ≠ 17 := by decide
      obtain ⟨h4, h6, h16, h17⟩ := hh a ha
      exact hOther a h4 h6 h16 h17
    have hT₀ := (hOther 0 (by decide) (by decide) (by decide) (by decide)).trans h₀
    have hT₄ : T (l 4) = cnt true n := (hP _ (ne (by decide)) (ne (by decide))).trans
      (update_self _ _ _)
    have hZero := (hOther 18 (by decide) (by decide) (by decide) (by decide)).trans h₁₈
    have hCount := spokeRingFree_length_le rows base m i
    have hRun := emitSpokePair_run l T rows m base total n i N L hT hT₀ hT₄ hDone hZero
      (by omega) (by omega) hb ht (by dsimp only [n, vs]; omega)
    refine ⟨U, hRun, ?_, ?_, ?_⟩
    · simp [U, setTwo]
    · simp [U, setTwo]
    · have hn : j + (vs (i + 1)).length = n + next.length := by
        simp only [vs, spokeRingFree_succ, List.length_append, n, next, Nat.add_assoc]
      have hT₆ : T (l 6) = w i := by
        rw [hP _ (ne (by decide)) (ne (by decide))]
        simp [state, setTwo]
      have hWord : w (i + 1) = W := by
        simp only [w, vs, spokeRingFree_succ, spokeRowsFrom_append, encodeEdgeRows_append,
          List.reverse_append, List.append_assoc, W, hT₆, n, next]
      intro k h16 h17
      by_cases h4 : k = l 4
      · subst k; simp [U, state, setTwo, hn]
      by_cases h6 : k = l 6
      · subst k; simp [U, state, setTwo, hWord]
      · exact (hState (i + 1) k h4 h6) ▸
          (by simp only [U, setTwo, update_of_ne h4, update_of_ne h6];
              exact (hP k h16 h17).trans (hState i k h4 h6))
  have hStart : P 0 S := by
    intro k _ _
    change S k = setTwo S (l 6) (l 4) (S (l 6)) (cnt true (j + 0)) k
    rw [Nat.add_zero, ← h₄, setTwo, update_eq_self, update_eq_self]
  have hRun := forUnary_run (l 16) (l 17) (ne (by decide)) (emitSpokePair l)
    m (spokePairBound N L) P hMono hBody S h₁₆ h₁₇ hStart
  refine hRun.weaken le_rfl (fun r T h => ?_)
  obtain ⟨rfl, ht16, ht17, htP⟩ := h
  apply congrArg (fun R : Store K => some ((), R))
  funext k
  by_cases h16 : k = l 16
  · subst k
    change T (l 16) = state m (l 16)
    rw [ht16, hState m (l 16) (ne (by decide)) (ne (by decide)), h₁₆]
  by_cases h17 : k = l 17
  · subst k
    change T (l 17) = state m (l 17)
    rw [ht17, hState m (l 17) (ne (by decide)) (ne (by decide)), h₁₇]
  exact htP k h16 h17

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
