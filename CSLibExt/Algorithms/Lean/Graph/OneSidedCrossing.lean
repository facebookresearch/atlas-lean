/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing.Matrix
public import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing.Subsets

/-!
# One-sided crossing minimization

Keep the first bank's order fixed and choose an order of the entire second bank. Return
the minimum number of crossing pairs of original edges together with an attaining
permutation. The validation and decision interfaces below use the simple-graph convention.
-/

public section

namespace Cslib.Algorithms.Lean.OneSidedCrossing

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
private theorem agree_on {c d : β → β → ℕ} {xs : List β}
    (eq : ∀ a ∈ xs, ∀ b ∈ xs, c a b = d a b) : value c xs = value d xs := by
  have ends {a b} (m : (a,b) ∈ pairs xs) : a ∈ xs ∧ b ∈ xs := by
    clear eq; induction xs with
    | nil => simp [pairs] at m
    | cons x l ih => rcases List.mem_append.mp m with p | p
                     · obtain ⟨y,m,h⟩ := List.mem_map.mp p; cases h; exact ⟨.head _,.tail _ m⟩
                     · exact ⟨.tail _ (ih p).1,.tail _ (ih p).2⟩
  unfold value; congr 1; apply List.map_congr_left; rintro ⟨a,b⟩ m
  exact eq _ (ends m).1 _ (ends m).2

/-- **Minimum crossings for a duplicate-free free bank.** When every free endpoint occurs
in that bank, the last-vertex subset program returns an optimal permutation of its labels,
including isolates. This raw function does not validate the banks or edges. Repeated edge
occurrences count with multiplicity; `checked` enforces the simple-graph convention.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [Lemma 3 and Eq. (3), p.
6](https://arxiv.org/pdf/2409.01942v1#page=6), for the ordered block split. The classical
witness implementation is given here. -/
def solve (U : List α) (W : List β) (E : List (α × β)) : ℕ × List β :=
  let D := matrix U W E
  minimumOrder (lookup W D) W

/-- **Attaining minimum for the original edge-list objective.** Assume the free bank has
no repeated label and contains every free endpoint. The returned permutation attains the
reported strict-inversion count and no other permutation has fewer. A shared endpoint does not
count as a crossing. Distinct edge occurrences contribute separately, even for repeated entries.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [§1 and Eq.
(3)](https://arxiv.org/pdf/2409.01942v1#page=6), for the fixed-bank objective and recurrence.
The edge-list equality and reconstruction are verified here. -/
theorem solve_spec (U : List α) (W : List β) (E : List (α × β)) (nd : W.Nodup)
    (ends : ∀ e ∈ E, e.2 ∈ W) :
    let z := solve U W E
    let crossings := fun l : List β => (E.product E).countP (fun p =>
      decide (U.idxOf p.1.1 < U.idxOf p.2.1 ∧ l.idxOf p.2.2 < l.idxOf p.1.2))
    z.2.Perm W ∧ crossings z.2 = z.1 ∧ IsLeast {k | ∃ q, q.Perm W ∧ crossings q = k} z.1 := by
  let D := matrix U W E; let c := lookup W D
  obtain ⟨perm,val,least⟩ := minimumOrder_spec c nd
  have same {q : List β} (pq : q.Perm W) : value c q = (E.product E).countP (fun p =>
      decide (U.idxOf p.1.1 < U.idxOf p.2.1 ∧ q.idxOf p.2.2 < q.idxOf p.1.2)) := by
    rw [← score_eq_edge_pairs U E q (pq.nodup_iff.mpr nd) (fun e m => pq.mem_iff.mpr (ends e m))]
    exact agree_on (fun _ ha _ hb => lookup_matrix U W E (pq.mem_iff.mp ha) (pq.mem_iff.mp hb))
  have att := (same perm).symm.trans val
  exact ⟨perm,att,⟨_,perm,att⟩,fun _ ⟨q,pq,e⟩ => (least q pq).trans_eq ((same pq).trans e)⟩

/-- **Optimizer for well-formed simple two-layer inputs.** Reject duplicate vertices,
repeated edges, or endpoints absent from their respective banks. Otherwise return the
attaining order and minimum, including a valid zero for empty or crossing-free drawings.

Source: simple bipartite drawing convention in S. Caroppo, G. Da Lozzo and G. Di Battista,
*Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024), [§1, p.
2](https://arxiv.org/pdf/2409.01942v1#page=2). -/
@[expose] def checked (U : List α) (W : List β) (E : List (α × β)) : Option (ℕ × List β) :=
  if U.Nodup ∧ W.Nodup ∧ E.Nodup ∧ ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ W then some (solve U W E) else none

/-- **Exact threshold with the simple-graph and edge-pair conventions.** There is a
validated return whose cost is at most the bound exactly when the instance is well formed
and some permutation gives at most that many crossing pairs. Neither assertion allows
reordering the fixed bank.

Source: fixed-layer decision and optimization formulations in S. Caroppo, G. Da Lozzo and G. Di
Battista, *Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024),
[§1, p. 2](https://arxiv.org/pdf/2409.01942v1#page=2). -/
theorem threshold_iff (U : List α) (W : List β) (E : List (α × β)) (k : ℕ) :
    (∃ z, checked U W E = some z ∧ z.1 ≤ k) ↔
    (U.Nodup ∧ W.Nodup ∧ E.Nodup ∧ ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ W) ∧
      ∃ l : List β, l.Perm W ∧ (E.product E).countP (fun p =>
        decide (U.idxOf p.1.1 < U.idxOf p.2.1 ∧ l.idxOf p.2.2 < l.idxOf p.1.2)) ≤ k := by
  by_cases valid : U.Nodup ∧ W.Nodup ∧ E.Nodup ∧ ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ W
  · obtain ⟨perm,att,least⟩ := solve_spec U W E valid.2.1 (fun e m => (valid.2.2.2 e m).2)
    have ok : checked U W E = some (solve U W E) := by unfold checked; rw [ite_eq_left valid]
    constructor
    · rintro ⟨z,hz,bound⟩; rw [ok,Option.some.injEq] at hz; subst z
      exact ⟨valid,_,perm,att.le.trans bound⟩
    · rintro ⟨_,l,pq,bound⟩; exact ⟨_,ok,(least.2 ⟨l,pq,rfl⟩).trans bound⟩
  · have bad : checked U W E = none := by unfold checked; rw [ite_eq_right valid]
    constructor
    · rintro ⟨_,hit,_⟩; rw [bad] at hit; cases hit
    · intro feasible; exact (valid feasible.1).elim

end Cslib.Algorithms.Lean.OneSidedCrossing
