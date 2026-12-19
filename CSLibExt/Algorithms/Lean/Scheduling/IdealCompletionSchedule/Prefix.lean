/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrecedenceWeightedCompletionDefs
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Prefix schedules and the last-job charge

A legal partial schedule contains each listed job only once; all prerequisites of a listed
job occur earlier. Thus the set of scheduled jobs is downward closed. All orders of a set
have the same elapsed processing time. Appending a ready job changes the original weighted
completion fold by exactly its weight times the new elapsed time.
-/

public section

namespace Cslib.Algorithms.Lean.IdealCompletionSchedule

open Finset MetaMathlibExt.Complexity.NPComplete.PrecedenceWeightedCompletion

/-- **Legal prefix schedule.** Job indices are distinct, are in range, and every listed
precedence constraint ending at a scheduled job is respected. An absent predecessor cannot
pass the position test: its index in the prefix is the prefix's length.

Source: Cygan, Pilipczuk, Pilipczuk and Wojtaszczyk, [§2.1, p. 3](https://arxiv.org/pdf/1108.0810v2#page=3),
for precedence-respecting orders of job subsets. -/
@[expose] def Legal (n : ℕ) (P : List (ℕ × ℕ)) (l : List ℕ) : Prop :=
  l.Nodup ∧ (∀ j ∈ l, j < n) ∧ ∀ e ∈ P, e.2 ∈ l → l.idxOf e.1 < l.idxOf e.2

/-- **Job ready for the next position.** All input precedence arcs ending at the job
start in the completed set. Freshness and index bounds are checked separately.

Source: the downward-closed prefix restriction of Cygan et al.,
[§2.2, p. 4](https://arxiv.org/pdf/1108.0810v2#page=4). -/
@[expose] def Ready (P : List (ℕ × ℕ)) (S : Finset ℕ) (j : ℕ) : Prop :=
  ∀ e ∈ P, e.2 = j → e.1 ∈ S

/-- **Decidable readiness.** Check every input precedence pair whose target is the candidate job.

Source: the prefix test in Cygan et al., [§2.2](https://arxiv.org/pdf/1108.0810v2#page=4). -/
instance instDecidableReady (P : List (ℕ × ℕ)) (S : Finset ℕ) (j : ℕ) :
    Decidable (Ready P S j) := by
  unfold Ready; infer_instance

private lemma in_prefix {l : List ℕ} {u v} (h : l.idxOf u < l.idxOf v) : u ∈ l :=
  List.idxOf_lt_length_iff.mp (h.trans_le List.idxOf_le_length)

/-- **Reachable sets are downward closed.** Every constraint leading to a member of
a legal prefix has its predecessor in the same prefix. Applying this repeatedly also
includes indirect prerequisites.

Source: Cygan et al., [§2.2, p. 4](https://arxiv.org/pdf/1108.0810v2#page=4). -/
theorem Legal.closed {n P l} (ok : Legal n P l) {e} (h : e ∈ P) (m : e.2 ∈ l) : e.1 ∈ l :=
  in_prefix (ok.2.2 e h m)

/-- **When a last job may be appended.** The extended list is a legal prefix exactly
when its original prefix was legal and the new job is in range, unused and ready. This
holds for arbitrary precedence lists, without an acyclicity assumption.

Source: Cygan et al., [§2.1, (1), pp. 3–4](https://arxiv.org/pdf/1108.0810v2#page=3), use a
last job in a feasible prefix; the list characterization is proved here. -/
theorem legal_snoc {n P l j} : Legal n P (l ++ [j]) ↔
    Legal n P l ∧ j < n ∧ j ∉ l ∧ Ready P l.toFinset j := by
  have old {x} (hx : x ∈ l) : (l ++ [j]).idxOf x = l.idxOf x := by simp [List.idxOf_append,hx]
  have miss {x} (hx : x ∉ l) : l.length ≤ (l ++ [j]).idxOf x := by
    simp [List.idxOf_append,hx]
  constructor
  · rintro ⟨distinct,range,pre⟩
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp distinct)
    change j ∉ l at fresh; change l.Nodup at nd
    have last : (l ++ [j]).idxOf j = l.length := by simp [List.idxOf_append,fresh]
    refine ⟨⟨nd,fun x m => range x (List.mem_append_left _ m),?_⟩,range j (by simp),fresh,?_⟩
    · intro e he m; have pos := pre e he (List.mem_append_left _ m); rw [old m] at pos
      by_cases u : e.1 ∈ l
      · rwa [old u] at pos
      · exact False.elim ((miss u).not_gt (pos.trans_le List.idxOf_le_length))
    · intro e he eq; have pos := pre e he (show e.2 ∈ l ++ [j] by simp [eq]); rw [eq,last] at pos
      exact List.mem_toFinset.mpr (by by_contra absent; exact (miss absent).not_gt pos)
  · rintro ⟨ok,bound,fresh,ready⟩
    refine ⟨List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh,ok.1⟩),?_,?_⟩
    · intro x m; rcases List.mem_append.mp m with h | h
      · exact ok.2.1 x h
      · obtain rfl := List.mem_singleton.mp h; exact bound
    · intro e he m; rcases List.mem_append.mp m with tail | tail
      · rw [old tail,old (ok.closed he tail)]; exact ok.2.2 e he tail
      · have eq := List.mem_singleton.mp tail; have u := List.mem_toFinset.mp (ready e he eq)
        rw [old u,eq]; simpa [List.idxOf_append,fresh] using List.idxOf_lt_length_of_mem u

/-- **Elapsed processing time of a completed set.** Sum the original processing times
of its indices, regardless of order. Out-of-range indices contribute zero by convention;
the solver only uses sets of actual jobs.

Source: Cygan et al., [§2.1, p. 3](https://arxiv.org/pdf/1108.0810v2#page=3), for prefix
independence; here this sum supplies the last job's weighted completion charge. -/
@[expose] def elapsed (jobs : List (ℕ × ℕ)) (S : Finset ℕ) := ∑ j ∈ S, (jobs.getD j (0,0)).1

private lemma fold_time (jobs : List (ℕ × ℕ)) (l : List ℕ) (s : ℕ × ℕ) :
    (l.foldl (WeightedCompletionStep jobs) s).1 =
      s.1 + (l.map fun j => (jobs.getD j (0,0)).1).sum := by
  induction l generalizing s with
  | nil => simp
  | cons j l ih => simp [ih,WeightedCompletionStep,Nat.add_assoc]

/-- **Exact last-job charge in the original model.** For a duplicate-free prefix,
appending a job adds its weight times the sum of the prefix processing time and its
own duration. Neither durations nor weights must be strictly positive.

Source: Cygan et al., [§2.1, (1)](https://arxiv.org/pdf/1108.0810v2#page=3), describe the
unit-weight last-job split. The weighted fold identity here uses the actual completion times. -/
theorem weighted_snoc (jobs : List (ℕ × ℕ)) (l : List ℕ) (nd : l.Nodup) (j : ℕ) :
    WeightedCompletion jobs (l ++ [j]) = WeightedCompletion jobs l +
      (jobs.getD j (0,0)).2 * (elapsed jobs l.toFinset + (jobs.getD j (0,0)).1) := by
  have p : elapsed jobs l.toFinset = (l.map fun j => (jobs.getD j (0,0)).1).sum := by
    unfold elapsed; exact List.sum_toFinset _ nd
  simp [WeightedCompletion,List.foldl_append,WeightedCompletionStep,fold_time,p]

end Cslib.Algorithms.Lean.IdealCompletionSchedule
