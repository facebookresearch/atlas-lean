/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackSuffixCountRun
import CSLibExt.Computability.CookLevin

/-!
# Running one last-occurrence deduplication step

A step reads one framed word, tests membership in its suffix, and updates the accumulator only
when the word has no later occurrence. The source and accumulator are the only live stacks at
loop boundaries. The cost charges the scanned word and every comparison in the suffix.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- A zero count means the raw word was absent. -/
theorem numWordMatches_eq_zero_iff (q : List Bool) (rows : List (List Bool)) :
    numWordMatches q rows = 0 ↔ q ∉ rows := by
  constructor
  · intro hz hm
    have ht : q ∈ rows.filter (fun w => decide (w = q)) := List.mem_filter.mpr ⟨hm, by simp⟩
    have hp := List.length_pos_of_mem ht
    change (rows.filter (fun w => decide (w = q))).length = 0 at hz
    omega
  · intro hn
    apply List.length_eq_zero_iff.mpr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro q' hq'
    obtain ⟨hq', h⟩ := List.mem_filter.mp hq'
    exact hn ((of_decide_eq_true h) ▸ hq')

/-- At a loop boundary retain the two live words and leave every work stack empty. -/
def DedupReady (l : Fin 11 ↪ K) (S : Store K) : Prop :=
  S (l 1) = [] ∧ S (l 2) = [] ∧ ∀ i : Fin 11, 4 ≤ i.val → S (l i) = []

omit [DecidableEq K] in
private theorem slot_ne {i j : Fin 11} (l : Fin 11 ↪ K) (h : i ≠ j) : l i ≠ l j :=
  fun he => h (l.injective he)

omit [DecidableEq K] in
private theorem high_ne (l : Fin 11 ↪ K) (i : Fin 11) (hi : 4 ≤ i.val)
    (j : Fin 11) (hj : j.val < 4) : l i ≠ l j := by
  apply slot_ne
  intro he
  have h := congrArg Fin.val he
  omega

/-- Test a completed count and either frame or discard the selected word. -/
theorem finishDedupPayload_run (l : Fin 11 ↪ K) (S : Store K) (n : ℕ)
    (he : S (l 7) = []) :
    Works (bind (empty (l 7)) (finishDedupPayload l)) (n + (S (l 1)).length + 4)
      (update S (l 7) (cnt true n))
      (some (true, if n = 0 then setTwo S (l 1) (l 3) []
        ((delimit (S (l 1))).reverse ++ S (l 3)) else update S (l 1) [])) := by
  let T := update S (l 7) (cnt true n)
  have hT7 : T (l 7) = cnt true n := update_self _ _ _
  have hClear := clear_run (l 7) T
  have hBack : update T (l 7) [] = S := by
    dsimp only [T]
    rw [update_idem, ← he, update_eq_self]
  have hLen : (T (l 7)).length = n := by rw [hT7]; simp [cnt]
  rw [hBack, hLen] at hClear
  by_cases hn : n = 0
  · have hE : Works (empty (l 7)) 1 T (some (true, T)) := by
      simpa [hT7, hn, cnt] using empty_run (l 7) T
    have hF := frame_run (l 1) (l 3) (slot_ne l (by decide)) S
    have hLast := bind_some (q := fun _ => pure true) hF (pure_run true _)
    have hCont : Works (finishDedupPayload l true) (n + 1 + ((S (l 1)).length + 1 + 1)) T
        (some (true, setTwo S (l 1) (l 3) [] ((delimit (S (l 1))).reverse ++ S (l 3)))) :=
      bind_some (q := fun _ => bind (frame (l 1) (l 3)) (fun _ => pure true)) hClear hLast
    rw [ite_eq_left hn]
    exact (bind_some (q := finishDedupPayload l) hE hCont).mono (by omega)
  · have hEmpty : (T (l 7)).isEmpty = false := by
      rw [hT7]
      cases n with
      | zero => contradiction
      | succ n => rfl
    have hE : Works (empty (l 7)) 1 T (some (false, T)) := by
      simpa only [hEmpty] using empty_run (l 7) T
    have hF := clear_run (l 1) S
    have hLast := bind_some (q := fun _ => pure true) hF (pure_run true _)
    have hCont : Works (finishDedupPayload l false) (n + 1 + ((S (l 1)).length + 1 + 1)) T
        (some (true, update S (l 1) [])) :=
      bind_some (q := fun _ => bind (clear (l 1)) (fun _ => pure true)) hClear hLast
    rw [ite_eq_right hn]
    exact (bind_some (q := finishDedupPayload l) hE hCont).mono (by omega)

/-- The store after retaining or discarding one word, with the suffix ready to scan. -/
def dedupStepStore (l : Fin 11 ↪ K) (S : Store K) (w : List Bool) (ws : List (List Bool)) :
    Store K := setTwo S (l 0) (l 3) (ws.flatMap delimit)
      ((if w ∈ ws then [] else (delimit w).reverse) ++ S (l 3))

/-- There is at least one bit per framed word, even for an empty payload. -/
theorem frameCount_le (ws : List (List Bool)) : ws.length ≤ (ws.flatMap delimit).length := by
  induction ws with
  | nil => exact le_rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, length_delimit]
    omega

/-- One successful iteration consumes exactly one frame. -/
theorem dedupFrameStep_run (l : Fin 11 ↪ K) (S : Store K) (w : List Bool)
    (ws : List (List Bool)) (N : ℕ) (hx : S (l 0) = delimit w ++ ws.flatMap delimit)
    (hN : (S (l 0)).length ≤ N) (hS : DedupReady l S) :
    Works (dedupFrameStep l) (7 * N + 9 + (ws.length + 1) * (5 * N + 12)) S
      (some (true, dedupStepStore l S w ws)) := by
  have ne {i j : Fin 11} (h : i ≠ j) : l i ≠ l j := slot_ne l h
  have hE : Works (empty (l 0)) 1 S (some (false, S)) := by
    have hnonempty : (S (l 0)).isEmpty = false := by
      rw [hx]
      have hp : 0 < (delimit w).length := by rw [length_delimit]; omega
      cases he : delimit w <;> simp_all
    simpa only [hnonempty] using empty_run (l 0) S
  let A := setTwo S (l 0) (l 1) (ws.flatMap delimit) w
  have hDec : undelimit (S (l 0)) = some (w, ws.flatMap delimit) :=
    (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mpr hx
  have hSplit : Works (splitFrame (l 0) (l 1) (l 2)) ((S (l 0)).length + 2) S
      (some ((), A)) := by
    have h := splitFrame_run (l 0) (l 1) (l 2) (ne (by decide)) (ne (by decide))
      (ne (by decide)) S hS.2.1
    simpa only [hDec, Option.map_some, hS.1, List.append_nil] using h
  have hA0 : A (l 0) = ws.flatMap delimit := by
    simp [A, setTwo, ne (show (0 : Fin 11) ≠ 1 by decide)]
  have hA1 : A (l 1) = w := update_self _ _ _
  have hA3 : A (l 3) = S (l 3) := by
    simp [A, setTwo, ne (show (3 : Fin 11) ≠ 1 by decide), ne (show (3 : Fin 11) ≠ 0 by decide)]
  have hAh (i : Fin 11) (hi : 4 ≤ i.val) : A (l i) = [] := by
    dsimp only [A, setTwo]
    rw [update_of_ne (high_ne l i hi 1 (by decide)),
      update_of_ne (high_ne l i hi 0 (by decide)), hS.2.2 i hi]
  have hSize : (A (l 0)).length ≤ N := by
    rw [hA0]
    rw [hx, List.length_append] at hN
    omega
  have hCount := dedupSuffixCount_run l A ws w N hA0 hSize hA1 hAh
  have hFinish := finishDedupPayload_run l A (numWordMatches w ws) (hAh 7 (by decide))
  have hOut : (if numWordMatches w ws = 0 then setTwo A (l 1) (l 3) []
        ((delimit (A (l 1))).reverse ++ A (l 3)) else update A (l 1) []) =
      dedupStepStore l S w ws := by
    rw [hA1, hA3]
    have hReset : update A (l 1) [] = update S (l 0) (ws.flatMap delimit) := by
      dsimp only [A, setTwo]
      rw [update_idem]
      have he : (update S (l 0) (ws.flatMap delimit)) (l 1) = [] := by
        rw [update_of_ne (ne (show (1 : Fin 11) ≠ 0 by decide)), hS.1]
      rw [← he, update_eq_self]
    by_cases hw : w ∈ ws
    · have hc : numWordMatches w ws ≠ 0 := fun he => (numWordMatches_eq_zero_iff w ws).mp he hw
      rw [ite_eq_right hc, dedupStepStore, ite_eq_left hw, List.nil_append, hReset, setTwo]
      have he : (update S (l 0) (ws.flatMap delimit)) (l 3) = S (l 3) :=
        update_of_ne (ne (show (3 : Fin 11) ≠ 0 by decide)) _ _
      rw [← he, update_eq_self]
    · rw [ite_eq_left ((numWordMatches_eq_zero_iff w ws).mpr hw), dedupStepStore, ite_eq_right hw,
        setTwo, hReset, setTwo]
  rw [hOut] at hFinish
  have hSuffix := bind_some (q := fun _ => bind (empty (l 7)) (finishDedupPayload l))
    hCount hFinish
  let next := bind (bind (copy (l 0) (l 4) (l 10))
    (fun _ => countFramedMatches (suffixCountLayout l)))
      (fun _ => bind (empty (l 7)) (finishDedupPayload l))
  have hRead := bind_some (q := fun _ => next) hSplit hSuffix
  have hStep := bind_some (q := fun done => if done then pure false else
    bind (splitFrame (l 0) (l 1) (l 2)) (fun _ => next)) hE hRead
  refine hStep.mono ?_
  have hCountLen : numWordMatches w ws ≤ ws.length := List.length_filter_le _ _
  have hRowCount := frameCount_le ws
  have hSize' := hN
  rw [hA1]
  rw [hx, List.length_append, length_delimit] at hSize'
  omega

end Cslib.Complexity.PolynomialEncoding.StackWords
