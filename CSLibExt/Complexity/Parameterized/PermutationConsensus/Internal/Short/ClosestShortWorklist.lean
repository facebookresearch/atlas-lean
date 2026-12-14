/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortAccepts
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSearchBounds
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestTypedWorklist

/-! # Closest Short Worklist -/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace

open Equiv Equiv.Perm
open Cslib.Complexity.DepthFirst.Typed (Outcome Visits)

variable {n : ℕ}

/- A worklist entry is the remaining depth and current candidate permutation. -/
abbrev SearchNode (n : ℕ) := ℕ × Perm (Fin n)

/- A uniform fanout for either layer of the short search. -/
def fanout (d : ℕ) : ℕ := 18 * d * (12 * d + 1)

/- Maximum number of visits for one depth-`d` bounded search. -/
def visitCap (d : ℕ) : ℕ := (fanout d + 1) ^ d

@[simp] lemma visitCap_zero : visitCap 0 = 1 := rfl

lemma visitCap_pos (d : ℕ) : 1 ≤ visitCap d := Nat.pow_pos (by unfold fanout; omega)

private lemma local_fanout {b d : ℕ} {s : Finset (Fin n)} (hb : b ≤ 2 * d)
    (hs : s.card ≤ 3 * b) : (movesNear (3 * b) s).length ≤ fanout d := by
  calc
    _ ≤ 3 * ((12 * d + 1) * (6 * d)) := length_searchChoices_le hb hs
    _ = fanout d := by unfold fanout; ring

def children (r : ℕ) (x : Perm (Fin n)) (ms : List (ShortLocalMove n)) : List (SearchNode n) :=
  ms.map fun m => (r, x * m.perm)

/- One visit of the inner worklist, with the target and admissible positional moves fixed. -/
def innerClassify (ms : List (ShortLocalMove n)) (y : Perm (Fin n)) (a : SearchNode n) :
    Outcome (SearchNode n) :=
  if permWord a.2 == permWord y then .yes else
  match a.1 with
  | 0 => .skip
  | r + 1 => .children (children r a.2 ms)

lemma innerClassify_correct (ms : List (ShortLocalMove n)) (y : Perm (Fin n)) (a : SearchNode n) :
    match innerClassify ms y a with
    | .yes => radiusDfs ms y a.1 a.2 = true
    | .skip => radiusDfs ms y a.1 a.2 = false
    | .children cs => radiusDfs ms y a.1 a.2 = cs.any (fun z => radiusDfs ms y z.1 z.2) := by
  obtain ⟨r, x⟩ := a
  cases r <;> cases h : permWord x == permWord y <;>
    simp [innerClassify, radiusDfs, children, h, List.any_map, Function.comp_def]

lemma inner_children_bound {ms : List (ShortLocalMove n)} {y : Perm (Fin n)}
    {a : SearchNode n} {cs : List (SearchNode n)} {b : ℕ} (hm : ms.length ≤ b)
    (h : innerClassify ms y a = .children cs) : cs.length ≤ b ∧ ∀ z ∈ cs, z.1 < a.1 := by
  obtain ⟨r, x⟩ := a
  cases r with
  | zero => cases he : permWord x == permWord y <;> simp [innerClassify, he] at h
  | succ r =>
    cases he : permWord x == permWord y with
    | true => simp [innerClassify, he] at h
    | false =>
      have h' : Outcome.children (children r x ms) = .children cs := by
        simpa only [innerClassify, he, Bool.false_eq_true, ite_false] using h
      obtain rfl := Outcome.children.inj h'.symm
      refine ⟨by simpa only [children, List.length_map] using hm, ?_⟩
      intro z hz
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hz
      exact Nat.lt_succ_self r

/- The radius test either rejects by the disagreement cutoff without starting a DFS,
or runs the inner classifier on one root. Counts include only inner visits. -/
inductive RadiusRun (d : ℕ) (x y : Perm (Fin n)) : Bool → ℕ → Prop
  | cutoff : 3 * d < (disagreement x y).card → RadiusRun d x y false 0
  | traced {answer log} : ¬ 3 * d < (disagreement x y).card →
      Visits (innerClassify (movesNear (3 * d) (disagreement x y)) y) [(d, x)] answer log →
      RadiusRun d x y answer log.length

lemma radius_run (d : ℕ) (x y : Perm (Fin n)) :
    ∃ v, RadiusRun d x y (radiusTest d x y) v ∧ v ≤ visitCap d := by
  by_cases hc : 3 * d < (disagreement x y).card
  · exact ⟨0, by simpa only [radiusTest, hc, ite_true] using (RadiusRun.cutoff hc), Nat.zero_le _⟩
  · let ms := movesNear (3 * d) (disagreement x y)
    have hm : ms.length ≤ fanout d := local_fanout (by omega) (Nat.le_of_not_gt hc)
    obtain ⟨log, hlog, hlen⟩ := DepthFirst.Typed.exists_visits (innerClassify ms y)
      (fun z => radiusDfs ms y z.1 z.2) Prod.fst (fanout d)
      (fun a => by
        have ha := innerClassify_correct ms y a
        cases he : innerClassify ms y a <;> simp only [he] at ha ⊢ <;> exact ha)
      (fun _ _ h => inner_children_bound hm h) [(d, x)]
    refine ⟨log.length, ?_, by simpa [visitCap] using hlen⟩
    have hv : Visits (innerClassify ms y) [(d, x)] (radiusDfs ms y d x) log := by simpa using hlog
    simpa only [radiusTest, hc, ite_false] using (RadiusRun.traced hc hv)

/- The row scanner proceeds left to right and stops at its first failed radius check.
The cost is the sum of the actual inner DFS visits over the scanned prefix. -/
inductive RowScan (d : ℕ) (x : Perm (Fin n)) : List (Perm (Fin n)) → Option (Perm (Fin n)) → ℕ →
  Prop
  | empty : RowScan d x [] none 0
  | pass {y ys answer v w} : RadiusRun d x y true v → RowScan d x ys answer w →
      RowScan d x (y :: ys) answer (v + w)
  | fail {y ys v} : RadiusRun d x y false v → RowScan d x (y :: ys) (some y) v

/- The deterministic choice of a failing row, if there is one. -/
def firstFailure (d : ℕ) (x : Perm (Fin n)) (rows : List (Perm (Fin n))) : Option (Perm (Fin n)) :=
  rows.find? fun y => !(radiusTest d x y)

lemma row_scan (d : ℕ) (x : Perm (Fin n)) (rows : List (Perm (Fin n))) :
    ∃ v, RowScan d x rows (firstFailure d x rows) v ∧ v ≤ rows.length * visitCap d := by
  induction rows with
  | nil => exact ⟨0, .empty, by simp⟩
  | cons y ys ih =>
    obtain ⟨v, hv, hb⟩ := radius_run d x y
    cases ht : radiusTest d x y with
    | false =>
      rw [ht] at hv
      refine ⟨v, ?_, ?_⟩
      · simpa [firstFailure, List.find?, ht] using (RowScan.fail (ys := ys) hv)
      · simp only [List.length_cons, Nat.succ_mul]; omega
    | true =>
      rw [ht] at hv
      obtain ⟨w, hw, hbw⟩ := ih
      refine ⟨v + w, ?_, ?_⟩
      · simpa [firstFailure, List.find?, ht] using (RowScan.pass hv hw)
      · simp only [List.length_cons, Nat.succ_mul]; omega

/- One visit of the outer worklist. The guard only rejects ill-budgeted external nodes. -/
def outerClassify (rows : List (Perm (Fin n))) (d : ℕ) (a : SearchNode n) : Outcome (SearchNode n)
  :=
  if d < a.1 then .skip else
  match firstFailure d a.2 rows with
  | none => .yes
  | some y =>
    match a.1 with
    | 0 => .skip
    | r + 1 =>
      let s := disagreement a.2 y
      if 3 * (d + (r + 1)) < s.card then .skip
      else .children (children r a.2 (movesNear (3 * (d + (r + 1))) s))

/- Result of an outer node, extended by rejection outside its outer budget. -/
def outerValue (rows : List (Perm (Fin n))) (d : ℕ) (a : SearchNode n) : Bool :=
  if d < a.1 then false else centerDfs rows d a.1 a.2

lemma outerClassify_correct (rows : List (Perm (Fin n))) (d : ℕ) (a : SearchNode n) :
    match outerClassify rows d a with
    | .yes => outerValue rows d a = true
    | .skip => outerValue rows d a = false
    | .children cs => outerValue rows d a = cs.any (outerValue rows d) := by
  obtain ⟨r, x⟩ := a
  have he : firstFailure d x rows = rows.find? (fun y => !(radiusTest d x y)) := rfl
  cases r with
  | zero => cases h : rows.find? (fun y => !(radiusTest d x y)) <;>
      simp [outerClassify, outerValue, centerDfs, he, h]
  | succ r =>
    by_cases hr : d < r + 1
    · simp [outerClassify, outerValue, hr]
    cases h : rows.find? (fun y => !(radiusTest d x y)) with
    | none => simp [outerClassify, outerValue, centerDfs, hr, he, h]
    | some y =>
      have hprev : ¬ d < r := by omega
      by_cases hc : 3 * (d + (r + 1)) < (disagreement x y).card <;>
        simp [outerClassify, outerValue, centerDfs, hr, he, h, hc, children, List.any_map,
          Function.comp_def, hprev]

lemma outer_children_bound {rows : List (Perm (Fin n))} {d : ℕ} {a : SearchNode n}
    {cs : List (SearchNode n)} (h : outerClassify rows d a = .children cs) :
    cs.length ≤ fanout d ∧ ∀ z ∈ cs, z.1 < a.1 := by
  obtain ⟨r, x⟩ := a
  cases r with
  | zero => cases he : firstFailure d x rows <;> simp [outerClassify, he] at h
  | succ r =>
    by_cases hr : d < r + 1
    · simp [outerClassify, hr] at h
    cases he : firstFailure d x rows with
    | none => simp [outerClassify, hr, he] at h
    | some y =>
      by_cases hc : 3 * (d + (r + 1)) < (disagreement x y).card
      · simp [outerClassify, hr, he, hc] at h
      have h' : Outcome.children (children r x
          (movesNear (3 * (d + (r + 1))) (disagreement x y))) = .children cs := by
        simpa only [outerClassify, hr, he, hc, ite_false] using h
      obtain rfl := Outcome.children.inj h'.symm
      refine ⟨?_, ?_⟩
      · simpa only [children, List.length_map] using
          local_fanout (by omega : d + (r + 1) ≤ 2 * d) (Nat.le_of_not_gt hc)
      · intro z hz
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hz
        exact Nat.lt_succ_self r

lemma outer_run (first : Perm (Fin n)) (rest : List (Perm (Fin n))) (d : ℕ) :
    ∃ log, Visits (outerClassify (first :: rest) d) [(d, first)] (solve first rest d) log ∧
      log.length ≤ visitCap d := by
  let rows := first :: rest
  obtain ⟨log, hlog, hlen⟩ := DepthFirst.Typed.exists_visits (outerClassify rows d)
    (outerValue rows d) Prod.fst (fanout d)
    (fun a => by
      have ha := outerClassify_correct rows d a
      cases he : outerClassify rows d a <;> simp only [he] at ha ⊢ <;> exact ha)
    (fun _ _ h => outer_children_bound h) [(d, first)]
  exact ⟨log, by simpa [outerValue, solve, rows] using hlog, by simpa [visitCap] using hlen⟩

/- Inner visits charged to one outer visit. Ill-budgeted external nodes do not scan rows. -/
def NodeScan (d : ℕ) (rows : List (Perm (Fin n))) (a : SearchNode n) (v : ℕ) : Prop :=
  if d < a.1 then v = 0 else RowScan d a.2 rows (firstFailure d a.2 rows) v

/- Sum of inner visits for the given outer visit log. -/
inductive NestedScans (d : ℕ) (rows : List (Perm (Fin n))) : List (SearchNode n) → ℕ → Prop
  | empty : NestedScans d rows [] 0
  | cons {a log v w} : NodeScan d rows a v → NestedScans d rows log w →
      NestedScans d rows (a :: log) (v + w)

lemma nested_scans (d : ℕ) (rows : List (Perm (Fin n))) (log : List (SearchNode n)) :
    ∃ v, NestedScans d rows log v ∧ v ≤ log.length * (rows.length * visitCap d) := by
  induction log with
  | nil => exact ⟨0, .empty, by simp⟩
  | cons a log ih =>
    have one : ∃ v, NodeScan d rows a v ∧ v ≤ rows.length * visitCap d := by
      by_cases ha : d < a.1
      · exact ⟨0, by simp [NodeScan, ha], Nat.zero_le _⟩
      · simpa only [NodeScan, ha, ite_false] using row_scan d a.2 rows
    obtain ⟨v, hv, hb⟩ := one
    obtain ⟨w, hw, hbw⟩ := ih
    refine ⟨v + w, .cons hv hw, ?_⟩
    simp only [List.length_cons, Nat.succ_mul]
    omega

/- One outer visit plus the actual inner visits at all scanned rows. The two factors
of `visitCap` are the two distinct worklist layers. -/
lemma short_worklist_combined (first : Perm (Fin n)) (rest : List (Perm (Fin n))) (d : ℕ) :
    ∃ log v, Visits (outerClassify (first :: rest) d) [(d, first)] (solve first rest d) log ∧
      NestedScans d (first :: rest) log v ∧
      log.length + v ≤ ((first :: rest).length + 1) * (fanout d + 1) ^ (2 * d) := by
  let rows := first :: rest
  obtain ⟨log, hlog, hlo⟩ := outer_run first rest d
  obtain ⟨v, hinner, hvi⟩ := nested_scans d rows log
  refine ⟨log, v, hlog, hinner, ?_⟩
  calc
    log.length + v ≤ log.length * (1 + rows.length * visitCap d) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    _ ≤ visitCap d * (1 + rows.length * visitCap d) := Nat.mul_le_mul_right _ hlo
    _ ≤ visitCap d * ((rows.length + 1) * visitCap d) := by
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul, Nat.one_mul]
      have hp := visitCap_pos d
      omega
    _ = (rows.length + 1) * (fanout d + 1) ^ (2 * d) := by
      unfold visitCap
      rw [show 2 * d = d + d by omega, pow_add]
      ring

/- The canonical acceptance answer has a two-layer trace, whose total visit count scales
linearly in the number of rows and as `(d+2)^(20*(d+1))` in the radius. -/
lemma canonical_short_worklist {x : List ℕ} {xs : List (List ℕ)} {d : ℕ}
    (hw : wellFormed (x :: xs) = true) :
    ∃ (first : Perm (Fin x.length)) (rest : List (Perm (Fin x.length)))
        (log : List (SearchNode x.length)) (v : ℕ),
      (first :: rest).map permWord = x :: xs ∧
      Visits (outerClassify (first :: rest) d) [(d, first)]
        (accepts (.moves .shortBlock) .closest none (x :: xs, d)) log ∧
      NestedScans d (first :: rest) log v ∧
      log.length + v ≤ ((x :: xs).length + 1) * (d + 2) ^ (20 * (d + 1)) := by
  obtain ⟨first, rest, hm, hs⟩ := exists_canonical_short_solver x xs d hw
  obtain ⟨log, v, hlog, hi, hcost⟩ := short_worklist_combined first rest d
  have he : solve first rest d = accepts (.moves .shortBlock) .closest none (x :: xs, d) :=
    Bool.eq_iff_iff.mpr hs
  have hlen : (first :: rest).length = (x :: xs).length := by
    simpa only [List.length_map] using congrArg List.length hm
  refine ⟨first, rest, log, v, hm, he ▸ hlog, hi, hcost.trans ?_⟩
  rw [hlen]
  exact Nat.mul_le_mul_left _ (short_search_bound d)

/- With radius zero, one outer node and at most one inner node per row suffice. -/
lemma short_worklist_zero (first : Perm (Fin n)) (rest : List (Perm (Fin n))) :
    ∃ log v, Visits (outerClassify (first :: rest) 0) [(0, first)] (solve first rest 0) log ∧
      NestedScans 0 (first :: rest) log v ∧ log.length + v ≤ (first :: rest).length + 1 := by
  simpa only [Nat.mul_zero, pow_zero, Nat.mul_one] using short_worklist_combined first rest 0

/- The invalid empty input needs no root and has an empty, rejecting worklist trace. -/
lemma empty_short_worklist (d : ℕ) :
    Visits (outerClassify ([] : List (Perm (Fin n))) d) []
      (accepts (.moves .shortBlock) .closest none ([], d)) [] :=
  .empty

/- Convert the combined visit bound to a budget under specified costs per outer visit,
per scanned row (including cutoff/setup), and per inner visit. The cost of the initial
validator/preparation is separate. -/
lemma weighted_short_budget {m d outer inner : ℕ} (outerUnit setupUnit innerUnit : ℕ)
    (hv : outer + inner ≤ (m + 1) * (d + 2) ^ (20 * (d + 1))) :
    outer * (outerUnit + m * setupUnit) + inner * innerUnit ≤
      ((m + 1) * (outerUnit + m * setupUnit + innerUnit)) * (d + 2) ^ (20 * (d + 1)) := by
  let u := outerUnit + m * setupUnit + innerUnit
  calc
    _ ≤ outer * u + inner * u := Nat.add_le_add
      (Nat.mul_le_mul_left _ (by dsimp [u]; omega)) (Nat.mul_le_mul_left _ (by dsimp [u]; omega))
    _ = (outer + inner) * u := (Nat.add_mul ..).symm
    _ ≤ ((m + 1) * (d + 2) ^ (20 * (d + 1))) * u := Nat.mul_le_mul_right _ hv
    _ = _ := by ring

end Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
