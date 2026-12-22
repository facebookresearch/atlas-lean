/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
public import Mathlib.Order.Bounds.Basic
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Tauto

/-!
# Johnson's two-machine permutation flow shop

A list specifies a common order of jobs on both machines. A job's second operation can
start only after its first operation finishes and the preceding job releases the second
machine. Johnson's early/late ordering minimizes the final completion time. The proof
uses an interchange in arbitrary surrounding schedules, without requiring distinct jobs,
strictly positive times, or unique sort keys.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.FlowShop

variable {J : Type*} (a b : J → ℕ)

/-- **Advance the two completion times by one job.** From machine availability times
`(u,v)`, machine A finishes `j` at `u + a j`, and machine B finishes it at
`max v (u + a j) + b j`. This runs both operations as early as the common order permits.

Source: Della Croce and Schau, [§1, p. 1](https://arxiv.org/pdf/2512.06119v4#page=1), for the
nonpreemptive two-machine flow-shop model. -/
def advance (t : ℕ × ℕ) (j : J) : ℕ × ℕ :=
  (t.1 + a j, max t.2 (t.1 + a j) + b j)

/-- **Earliest completion times for a common job order.** Fold the one-job update over
the permutation from arbitrary initial machine availability times.

Source: Della Croce and Schau, [§1, pp. 1–2](https://arxiv.org/pdf/2512.06119v4#page=1), for
permutation schedules on machines A then B. -/
def finish (t : ℕ × ℕ) (jobs : List J) : ℕ × ℕ := jobs.foldl (advance a b) t

/-- **Permutation makespan from time zero.** Return the completion time of the last job
on B, or zero for no jobs. The order preserves job identities rather than replacing them
by a sorted list of processing-time pairs.

Source: Della Croce and Schau, [§1, p. 1](https://arxiv.org/pdf/2512.06119v4#page=1). -/
def makespan (jobs : List J) : ℕ := (finish a b (0,0) jobs).2

/-- **Feasible timing with possible idle time.** After a job, the first machine's new
completion time is at least its previous one plus the job's first duration. The second
machine must allow both its own previous work and this job's first operation to finish
before processing the second duration. `Timed` uses the same list order on both machines.

Source: Della Croce and Schau, [§1, p. 1](https://arxiv.org/pdf/2512.06119v4#page=1), for the
scheduling constraints. The relation here also allows idle gaps before either operation. -/
inductive Timed : ℕ × ℕ → List J → ℕ × ℕ → Prop where
  /-- No operations remain. -/
  | nil (t) : Timed t [] t
  /-- Complete the next job respecting both release times, then run the rest. -/
  | cons {t u f : ℕ × ℕ} {j : J} {l : List J}
      (first : t.1 + a j ≤ u.1) (second : max t.2 u.1 + b j ≤ u.2)
      (tail : Timed u l f) : Timed t (j :: l) f

private theorem monotone_finish (l : List J) {t u : ℕ × ℕ} (h : t ≤ u) :
    finish a b t l ≤ finish a b u l := by
  induction l generalizing t u with
  | nil => exact h
  | cons j l ih =>
    apply ih (t := advance a b t j) (u := advance a b u j)
    obtain ⟨h₁,h₂⟩ := h
    constructor <;> dsimp [advance] <;> omega

/-- **Earliest-start evaluation minimizes both completion times for its order.**
Deliberate waiting cannot improve a fixed common order, even when the
initial machine times are different.

Source: Della Croce and Schau, [§1, p. 1](https://arxiv.org/pdf/2512.06119v4#page=1), for the
permutation flow-shop model; the componentwise timing invariant is proved here. -/
theorem finish_isLeast (t : ℕ × ℕ) (l : List J) :
    IsLeast {u | Timed a b t l u} (finish a b t l) := by
  induction l generalizing t with
  | nil => exact ⟨.nil t, fun _ h => by cases h; rfl⟩
  | cons j l ih =>
    refine ⟨.cons le_rfl le_rfl (ih (advance a b t j)).1, ?_⟩
    intro f h; cases h with
    | @cons _ u _ _ _ first second tail =>
      have le : advance a b t j ≤ u := by
        constructor <;> dsimp [advance] <;> omega
      exact (monotone_finish a b l le).trans ((ih u).2 tail)

/-- **Johnson's precedence with ties.** The early jobs (`a ≤ b`) precede the late jobs.
Compare early jobs by nondecreasing A time and late jobs by nonincreasing B time.
Equal keys may be placed in either order.

Source: Della Croce and Schau, [§1 and Algorithm 1, pp. 1–2](https://arxiv.org/pdf/2512.06119v4#page=2). -/
def Before (i j : J) : Prop :=
  if a i ≤ b i then (if a j ≤ b j then a i ≤ a j else True)
  else (if a j ≤ b j then False else b j ≤ b i)

/-- **Executable comparison of Johnson keys.** Comparing natural processing times decides
which block and which within-block order to use.

Source: Della Croce and Schau, [Algorithm 1, p. 2](https://arxiv.org/pdf/2512.06119v4#page=2). -/
instance beforeDecidable (i j : J) : Decidable (Before a b i j) := by unfold Before; infer_instance

private theorem before_total (i j : J) : Before a b i j ∨ Before a b j i := by
  unfold Before; split_ifs <;> first | tauto | omega

private theorem before_trans {i j k : J} (ij : Before a b i j) (jk : Before a b j k) :
    Before a b i k := by
  unfold Before at *; split_ifs at * <;> omega

private theorem min_test {i j : J} (h : Before a b i j) :
    min (a i) (b j) ≤ min (a j) (b i) := by
  unfold Before at h; split_ifs at h <;> omega

/-- **Exact two-job interchange test.** Put `i` before `j` when the smaller of its A
time and `j`'s B time is no greater than the smaller of `j`'s A time and `i`'s B time.
This condition is necessary and sufficient for the isolated two-job comparison.

Source: Della Croce and Schau, [§1, pp. 1–2](https://arxiv.org/pdf/2512.06119v4#page=2), for
Johnson's ordering. The explicit two-job equivalence is proved here from completion times. -/
theorem pair_makespan_le_iff (i j : J) :
    makespan a b [i,j] ≤ makespan a b [j,i] ↔ min (a i) (b j) ≤ min (a j) (b i) := by
  simp only [makespan, finish, List.foldl_cons, List.foldl_nil, advance]; omega

private theorem swap_from {i j : J} (h : min (a i) (b j) ≤ min (a j) (b i)) (t : ℕ × ℕ) :
    finish a b t [i,j] ≤ finish a b t [j,i] := by
  constructor <;> dsimp [finish, advance] <;> omega

/-- **Interchange inside an arbitrary permutation schedule.** With any prefix and suffix,
putting an adjacent pair in the order certified by the two-job test cannot delay either
machine's final completion time. This remains true if B is still busy at the swap.

Source: Della Croce and Schau, [§1, pp. 1–2](https://arxiv.org/pdf/2512.06119v4#page=2), for
Johnson's rule. The contextual interchange inequality is proved here. -/
theorem interchange_le {i j : J} (h : min (a i) (b j) ≤ min (a j) (b i))
    (t : ℕ × ℕ) (pre post : List J) :
    finish a b t (pre ++ [i,j] ++ post) ≤ finish a b t (pre ++ [j,i] ++ post) := by
  simp only [finish, List.foldl_append]
  exact monotone_finish a b post (swap_from a b h (finish a b t pre))

private theorem move_to_front (i : J) (pre post : List J) (h : ∀ j ∈ pre, Before a b i j)
    (t : ℕ × ℕ) : finish a b t (i :: pre ++ post) ≤ finish a b t (pre ++ i :: post) := by
  induction pre generalizing t with
  | nil => rfl
  | cons j pre ih =>
    have swap := interchange_le a b (min_test a b (h j (by simp))) t [] (pre ++ post)
    have rest := ih (fun z hz => h z (by simp [hz])) (advance a b t j)
    exact swap.trans rest

/-- **Any Johnson-ordered permutation is optimal.** Against every reordering of the same
list, including repeated job identifiers, an order satisfying the two-block rule finishes
no later on either machine. This applies to arbitrary tie choices and machine availability.

Source: Della Croce and Schau, [§1 and Algorithm 1, pp. 1–2](https://arxiv.org/pdf/2512.06119v4#page=2),
for Johnson's optimal permutation. The statement with initial availability times follows here. -/
theorem sorted_finish_le {order other : List J} (sorted : order.Pairwise (Before a b))
    (perm : order.Perm other) (t : ℕ × ℕ) : finish a b t order ≤ finish a b t other := by
  induction order generalizing other t with
  | nil => obtain rfl := perm.nil_eq; rfl
  | cons i l ih =>
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem (perm.mem_iff.mp List.mem_cons_self)
    have p : l.Perm (pre ++ post) := (perm.trans (List.perm_middle)).cons_inv
    have first := (List.pairwise_cons.mp sorted).1
    have h (j) (hj : j ∈ pre) : Before a b i j :=
      first j (p.mem_iff.mpr (List.mem_append_left _ hj))
    have rest := ih (List.pairwise_cons.mp sorted).2 p (advance a b t i)
    exact rest.trans (move_to_front a b i pre post h t)

/-- **Executable Johnson schedule.** Sort the input job occurrences by the early/late
precedence rule. It needs no order or decidable equality on job identifiers.

Source: Della Croce and Schau, [Algorithm 1, p. 2](https://arxiv.org/pdf/2512.06119v4#page=2),
for the two sorted blocks; the implementation uses one merge sort with a block comparator. -/
def schedule (jobs : List J) : List J :=
  jobs.mergeSort (fun i j => decide (Before a b i j))

/-- **Johnson schedule correctness.** The output preserves the job multiset and has
Johnson order; its makespan is the least achievable by any common permutation with any
feasible timings (including deliberate idle gaps) from time zero.

Source: Della Croce and Schau, [§1 and Algorithm 1, pp. 1–2](https://arxiv.org/pdf/2512.06119v4#page=2),
for Johnson's makespan objective and optimal order. -/
theorem schedule_spec (jobs : List J) :
    (schedule a b jobs).Perm jobs ∧ (schedule a b jobs).Pairwise (Before a b) ∧
      IsLeast {z : ℕ | ∃ l : List J, l.Perm jobs ∧ ∃ f : ℕ × ℕ, Timed a b (0,0) l f ∧ f.2 = z}
        (makespan a b (schedule a b jobs)) := by
  have perm := List.mergeSort_perm jobs (fun i j => decide (Before a b i j))
  have sorted : (schedule a b jobs).Pairwise (Before a b) := by
    have law := List.pairwise_mergeSort (le := fun i j => decide (Before a b i j))
      (fun i j k h₁ h₂ => by
        simpa using before_trans a b (of_decide_eq_true h₁) (of_decide_eq_true h₂))
      (fun i j => by
        simpa only [Bool.or_eq_true, decide_eq_true_eq] using before_total a b i j) jobs
    simpa [schedule] using law
  refine ⟨perm, sorted, ⟨⟨_, perm, _, (finish_isLeast a b _ _).1, rfl⟩, ?_⟩⟩
  rintro _ ⟨l, p, f, feasible, rfl⟩
  exact ((sorted_finish_le a b sorted (perm.trans p.symm) (0,0)).trans
    ((finish_isLeast a b _ l).2 feasible)).2

private theorem first_finish (t : ℕ × ℕ) (l : List J) :
    (finish a b t l).1 = t.1 + (l.map a).sum := by
  induction l generalizing t with
  | nil => simp [finish]
  | cons j l ih =>
    change (finish a b (advance a b t j) l).1 = _
    rw [ih]; simp [advance, Nat.add_assoc]

/-- **Critical-job expression for a fixed common order.** For a nonempty list the
makespan is the greatest sum of A times up to and including a pivot job and B times
from that same pivot to the end. The pivot is counted once on each machine.

Source: Della Croce and Schau, [§§1–2, pp. 1–3](https://arxiv.org/pdf/2512.06119v4#page=3),
for the two-machine timing model; the split-position certificate is derived here. -/
theorem makespan_critical_job {l : List J} (non : l ≠ []) :
    IsGreatest {c : ℕ | ∃ pre j post, l = pre ++ j :: post ∧
      c = (pre.map a).sum + a j + b j + (post.map b).sum} (makespan a b l) := by
  have lowerB (l : List J) (t : ℕ × ℕ) : t.2 + (l.map b).sum ≤ (finish a b t l).2 := by
    induction l generalizing t with
    | nil => simp [finish]
    | cons j l ih =>
      have h := ih (advance a b t j)
      change _ ≤ (finish a b (advance a b t j) l).2
      apply le_trans _ h
      simp only [advance, List.map_cons, List.sum_cons]; omega
  have last (l : List J) (j : J) : makespan a b (l ++ [j]) =
      max (makespan a b l) ((l.map a).sum + a j) + b j := by
    dsimp only [makespan, finish]; rw [List.foldl_append]
    change max _ ((finish a b (0, 0) l).1 + a j) + b j = _
    rw [first_finish, Nat.zero_add]
  have attain (l : List J) (hne : l ≠ []) : ∃ pre j post, l = pre ++ j :: post ∧
      makespan a b l = (pre.map a).sum + a j + b j + (post.map b).sum := by
    induction l using List.reverseRecOn with
    | nil => contradiction
    | append_singleton l j ih =>
      by_cases h : makespan a b l ≤ (l.map a).sum + a j
      · exact ⟨l, j, [], rfl, by simp [last, max_eq_right h]⟩
      · have n : l ≠ [] := by rintro rfl; simp [makespan, finish] at h
        obtain ⟨p,i,s,eq,val⟩ := ih n
        exact ⟨p,i,s ++ [j], by simp [eq], by
          rw [last, max_eq_left (by omega), val]; simp [Nat.add_assoc]⟩
  refine ⟨attain l non, ?_⟩
  rintro c ⟨p, j, s, rfl, rfl⟩
  let t := finish a b (0,0) p
  have h := lowerB s (advance a b t j)
  have f : t.1 = (p.map a).sum := by simp [t, first_finish]
  change _ ≤ (List.foldl (advance a b) (0,0) (p ++ j :: s)).2
  rw [List.foldl_append]; change _ ≤ (finish a b (advance a b t j) s).2
  apply le_trans _ h
  simp only [advance, f]; omega

/-- **Reversibility of two-machine makespan.** Swapping the machine durations and
reversing the job list preserves its makespan. This holds even for lists that do not
satisfy Johnson's rule.

Source: Della Croce and Schau, [§2, Property 1, p. 3](https://arxiv.org/pdf/2512.06119v4#page=3),
for the reversal identity. -/
theorem makespan_reverse_swap (l : List J) : makespan b a l.reverse = makespan a b l := by
  have bound (a b : J → ℕ) (l : List J) : makespan a b l ≤ makespan b a l.reverse := by
    by_cases empty : l = []
    · subst l; rfl
    obtain ⟨pre,j,post,eq,cost⟩ := (makespan_critical_job a b empty).1
    apply (makespan_critical_job b a (by simpa using empty : l.reverse ≠ [])).2
    exact ⟨post.reverse,j,pre.reverse, by simp [eq, List.append_assoc], by
      simp [cost, List.map_reverse, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]⟩
  exact le_antisymm (by simpa using bound b a l.reverse) (bound a b l)

end Cslib.Algorithms.Lean.FlowShop
