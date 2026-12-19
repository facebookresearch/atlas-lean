/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.SingleMachine.SmithRule
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Shortest processing time first minimizes total completion time

Exchanging two adjacent jobs `a`, `b` of a schedule run from time `0` without idle time changes
the total completion time `∑ⱼ Cⱼ` by `p b - p a` (the unit-weight case of
`totalWeightedCompletionTime_swap`). Running the jobs in an order of nondecreasing processing time
is the unit-weight case of Smith's rule, so it minimizes the total completion time among the
schedules without idle time; and inserting idle time only delays every job, because in a feasible
schedule each job completes no earlier than it does when the same order is run from time `0`
without idle time.
-/

@[expose] public section

namespace Cslib.Scheduling.SingleMachine

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **Adjacent interchange for total completion time.** Let finitely many jobs have real
processing times `p`, run on one machine from time `0` without idle time or preemption, and let
`σ = l₁ ++ a :: b :: l₂` be a schedule. Exchanging the adjacent jobs `a` and `b` changes the total
completion time `F = ∑ⱼ Cⱼ` by `F(σ') - F(σ) = p b - p a`, where `σ' = l₁ ++ b :: a :: l₂`; so the
interchange strictly decreases `F` if `p a > p b` and leaves it unchanged if `p a = p b`.

Source: N. Shakhlevich, *Scheduling: Models and Algorithms*, School of Computing, University of
Leeds, 2004/2005, Handout 2, "Single machine problems", Section 1, p. 2 and the adjacent pairwise
interchange formula in Theorem 1, p. 3 (both weights equal to `1`),
<https://web-static.stern.nyu.edu/om/faculty/pinedo/scheduling/shakhlevich/handout02.pdf>. -/
theorem totalCompletionTime_swap (p : J → ℝ) {l₁ l₂ : List J} {a b : J}
    (hσ : IsSchedule (l₁ ++ a :: b :: l₂)) :
    totalWeightedCompletionTime p 1 (l₁ ++ b :: a :: l₂) -
        totalWeightedCompletionTime p 1 (l₁ ++ a :: b :: l₂) = p b - p a ∧
      (p b < p a → totalWeightedCompletionTime p 1 (l₁ ++ b :: a :: l₂) <
        totalWeightedCompletionTime p 1 (l₁ ++ a :: b :: l₂)) ∧
      (p a = p b → totalWeightedCompletionTime p 1 (l₁ ++ b :: a :: l₂) =
        totalWeightedCompletionTime p 1 (l₁ ++ a :: b :: l₂)) := by
  have h := totalWeightedCompletionTime_swap p 1 hσ.1
  simp only [Pi.one_apply, one_mul] at h
  have e : totalWeightedCompletionTime p 1 (l₁ ++ b :: a :: l₂) -
      totalWeightedCompletionTime p 1 (l₁ ++ a :: b :: l₂) = p b - p a := by linarith
  refine ⟨e, fun hlt => by linarith, fun heq => by linarith⟩

omit [Fintype J] in
/-- In a feasible schedule with start times `s`, in which the first job starts at time `t` or
later and each job starts no earlier than the previous one completes, every job `j` completes no
earlier than `t` plus its completion time when the same order runs from time `0` without idle
time. -/
private theorem add_completionTime_le (p : J → ℝ) (s : J → ℝ) :
    ∀ (σ : List J), σ.Nodup → σ.IsChain (fun i j => s i + p i ≤ s j) →
      ∀ t : ℝ, (∀ a ∈ σ.head?, t ≤ s a) → ∀ j ∈ σ, t + completionTime p σ j ≤ s j + p j
  | [], _, _, _, _, j, hj => absurd hj List.not_mem_nil
  | a :: l, hnd, hch, t, ht, j, hj => by
    have hta : t ≤ s a := ht a rfl
    by_cases hja : j = a
    · subst hja
      rw [completionTime_cons_self]
      linarith
    · have hjl : j ∈ l := (List.mem_cons.mp hj).resolve_left hja
      rw [completionTime_cons_of_ne p l hja]
      have hl := add_completionTime_le p s l (List.nodup_cons.mp hnd).2 hch.tail (t + p a)
        (fun b hb => by
          obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hjl)
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst hb
          have := (List.isChain_cons_cons.mp hch).1
          linarith) j hjl
      linarith

/-- **Shortest processing time first minimizes total completion time.** Let finitely many jobs
`j` have real processing times `p j ≥ 0`, all released at time `0`. A feasible nonpreemptive
schedule on one machine runs every job exactly once: a schedule `τ` (a list of all jobs) with
start times `s` such that the first job starts at a nonnegative time and each subsequent job
starts no earlier than the preceding job completes; job `j` completes at `s j + p j`. Some
schedule lists the jobs in an order of nondecreasing processing time, and running any such order
`σ` from time `0` without idle time, with completion times `completionTime p σ`, gives
`∑ⱼ Cⱼ(σ) ≤ ∑ⱼ (s j + p j)` for every feasible schedule `(τ, s)`. Jobs with equal processing times
may be ordered arbitrarily.

Sources: C. Stein (instructor) and N. Mohan (scribe), "Lecture 8: Sum of completion times with
release dates", IEOR 8100 Scheduling Algorithms lecture notes, Columbia University, 2016,
Section 1, <https://www1.columbia.edu/~cs2035/courses/ieor8100.F16/lec8.pdf>; N. Shakhlevich,
*Scheduling: Models and Algorithms*, School of Computing, University of Leeds, 2004/2005,
Handout 2, "Single machine problems", Section 1 and Theorem 1, pp. 1–3,
<https://web-static.stern.nyu.edu/om/faculty/pinedo/scheduling/shakhlevich/handout02.pdf>. -/
theorem spt_minimizes_totalCompletionTime {p : J → ℝ} (hp : ∀ j, 0 ≤ p j) :
    (∃ σ, IsSchedule σ ∧ σ.Pairwise fun i j => p i ≤ p j) ∧
      ∀ σ τ (s : J → ℝ), IsSchedule σ → (σ.Pairwise fun i j => p i ≤ p j) → IsSchedule τ →
        (∀ a ∈ τ.head?, 0 ≤ s a) → τ.IsChain (fun i j => s i + p i ≤ s j) →
        ∑ j, completionTime p σ j ≤ ∑ j, (s j + p j) := by
  obtain ⟨hex, hmin⟩ := smithRule_minimizes_totalWeightedCompletionTime (w := 1) hp
    (fun _ => zero_le_one)
  refine ⟨?_, fun σ τ s hσ hord hτ h0 hch => ?_⟩
  · obtain ⟨σ, hσ, hpw⟩ := hex
    exact ⟨σ, hσ, hpw.imp fun h => by simpa using h.2⟩
  · have h1 := hmin σ τ hσ hτ (hord.imp fun h => ⟨fun _ => one_pos, by simpa using h⟩)
    simp only [totalWeightedCompletionTime, Pi.one_apply, one_mul] at h1
    refine h1.trans (Finset.sum_le_sum fun j _ => ?_)
    have := add_completionTime_le p s τ hτ.1 hch 0 h0 j (hτ.2 j)
    linarith

end Cslib.Scheduling.SingleMachine
