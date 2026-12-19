/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LoadBalancing
public import MathlibExt.GameTheory.PotentialGame
public import Mathlib.Data.Fin.Rev
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-! # Unrelated machines and unbounded inefficiency of pure equilibria

Each job chooses a machine and incurs the total load on that machine. Processing time
can depend on both the job and the machine. Two jobs with times `1` on their own machines
and `K` on the other machines give a strict pure equilibrium with makespan `K`, although
switching both jobs to their own machines gives the optimal makespan `1`.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LoadBalancing.Unrelated

open Finset

variable {ι : Type*} [Fintype ι] {m : ℕ}

/-- Total processing time of the jobs placed on `j`, evaluated at that machine.

Source: B. Vöcking, [*Selfish Load Balancing*](https://www.cambridge.org/core/books/algorithmic-game-theory/selfish-load-balancing/7AAA0310D2D2D03B3F861C1B358F2DE7), *Algorithmic Game Theory*, Cambridge University Press, 2007, §20.1.1 (load on related machines).

The processing time `p i j` is allowed to depend arbitrarily on both indices. -/
def load (p : ι → Fin m → ℝ) (A : ι → Fin m) (j : Fin m) : ℝ :=
  LoadBalancing.load (fun i => p i j) A j

/-- A job minimizes its whole machine's load, including its own processing time.

Source: B. Vöcking, [*Selfish Load Balancing*](https://www.cambridge.org/core/books/algorithmic-game-theory/selfish-load-balancing/7AAA0310D2D2D03B3F861C1B358F2DE7), *Algorithmic Game Theory*, Cambridge University Press, 2007, §20.1.1. -/
def jobCost (p : ι → Fin m → ℝ) (i : ι) (A : ι → Fin m) : ℝ := load p A (A i)

/-- The makespan is the largest machine load, not the sum of the jobs' costs.

Source: B. Vöcking, [*Selfish Load Balancing*](https://www.cambridge.org/core/books/algorithmic-game-theory/selfish-load-balancing/7AAA0310D2D2D03B3F861C1B358F2DE7), *Algorithmic Game Theory*, Cambridge University Press, 2007, §20.1.1. -/
def makespan [NeZero m] (p : ι → Fin m → ℝ) (A : ι → Fin m) : ℝ :=
  univ.sup' univ_nonempty (load p A)

/-- Optimal makespan over all assignments. The infimum is a minimum because the
assignment space is finite and nonempty.

Source: B. Vöcking, [*Selfish Load Balancing*](https://www.cambridge.org/core/books/algorithmic-game-theory/selfish-load-balancing/7AAA0310D2D2D03B3F861C1B358F2DE7), *Algorithmic Game Theory*, Cambridge University Press, 2007, §20.1.1. -/
noncomputable def optimum [NeZero m] (p : ι → Fin m → ℝ) : ℝ := ⨅ A, makespan p A

/-- Moving to another machine changes its load by the job's processing time at the
**destination**, rather than its processing time on the old machine.

Source: B. Vöcking, [*Selfish Load Balancing*](https://www.cambridge.org/core/books/algorithmic-game-theory/selfish-load-balancing/7AAA0310D2D2D03B3F861C1B358F2DE7), *Algorithmic Game Theory*, Cambridge University Press, 2007, §20.1.1, Eq. (20.1) for the related-machine setting.

The identity for arbitrary job-specific times follows by inserting the incoming job. -/
theorem load_update_destination [DecidableEq ι] (p : ι → Fin m → ℝ) (A : ι → Fin m)
    (i : ι) (j : Fin m) (hj : j ≠ A i) :
    load p (Function.update A i j) j = load p A j + p i j := by
  have he : univ.filter (fun k => Function.update A i j k = j) =
      insert i (univ.filter (fun k => A k = j)) := by
    ext k
    by_cases hk : k = i
    · subst k
      simp
    · simp [hk]
  unfold load LoadBalancing.load
  rw [he, sum_insert (by simp [Ne.symm hj]), add_comm]

/-- A pure Nash equilibrium has no profitable unilateral reassignment. Equivalently,
each job's current cost is at most the destination load plus its time on that machine.

Source: B. Vöcking, [*Selfish Load Balancing*](https://www.cambridge.org/core/books/algorithmic-game-theory/selfish-load-balancing/7AAA0310D2D2D03B3F861C1B358F2DE7), *Algorithmic Game Theory*, Cambridge University Press, 2007, Proposition 20.2 for related machines.

The equivalence for unrelated machines is derived here using the updated destination load. -/
theorem isPureNash_iff [DecidableEq ι] (p : ι → Fin m → ℝ) (A : ι → Fin m) :
    PotentialGame.IsPureNash (jobCost p) A ↔
      ∀ i j, j ≠ A i → load p A (A i) ≤ load p A j + p i j := by
  constructor
  · intro h i j hj
    simpa only [jobCost, Function.update_self, load_update_destination p A i j hj] using h i j
  · intro h i j
    by_cases hj : j = A i
    · rw [hj, Function.update_eq_self]
    · simpa only [jobCost, Function.update_self, load_update_destination p A i j hj] using h i j hj

private theorem processingTime_le_makespan [NeZero m] {p : ι → Fin m → ℝ}
    (hp : ∀ i j, 0 ≤ p i j) (A : ι → Fin m) (i : ι) : p i (A i) ≤ makespan p A := by
  have h₁ : p i (A i) ≤ load p A (A i) := by
    unfold load LoadBalancing.load
    exact single_le_sum (fun k _ => hp k (A i)) (by simp)
  exact h₁.trans (le_sup' (load p A) (mem_univ (A i)))

private theorem load_at_of_injective (p : ι → Fin m → ℝ) {A : ι → Fin m}
    (hA : Function.Injective A) (i : ι) : load p A (A i) = p i (A i) := by
  classical
  have he : univ.filter (fun k => A k = A i) = {i} := by
    ext k
    simp [hA.eq_iff]
  unfold load LoadBalancing.load
  rw [he, sum_singleton]

private theorem makespan_of_constant_load [NeZero m] (p : ι → Fin m → ℝ) (A : ι → Fin m)
    (c : ℝ) (h : ∀ j, load p A j = c) : makespan p A = c := by
  unfold makespan
  rw [show load p A = fun _ => c from funext h, sup'_const]

/-- Two jobs each take time `1` on their own machine and `K` on the other machine.

Source: C. Chen, P. Giessler, A. Mamageishvili, M. Mihalák, and P. Penna,
[*Sequential Solutions in Machine Scheduling Games*](https://arxiv.org/abs/1611.04159v4), §1,
Example 1 (the processing-time table). -/
def twoJobTimes (K : ℝ) (i j : Fin 2) : ℝ := if i = j then 1 else K

/-- Sending each job to its own machine gives one unit of load per machine and is
optimal when every processing time is at least `1` (`K ≥ 1`).

Source: C. Chen, P. Giessler, A. Mamageishvili, M. Mihalák, and P. Penna,
[*Sequential Solutions in Machine Scheduling Games*](https://arxiv.org/abs/1611.04159v4), §1,
Example 1 (optimal makespan).

Here `K ≥ 1` gives a lower bound for every assignment, not just for the crossed one. -/
theorem optimum_twoJobTimes {K : ℝ} (hK : 1 ≤ K) : optimum (twoJobTimes K) = 1 := by
  have hnonneg : ∀ i j, 0 ≤ twoJobTimes K i j := by
    intro i j
    unfold twoJobTimes
    split
    · exact zero_le_one
    · exact zero_le_one.trans hK
  have hdiag : ∀ j, load (twoJobTimes K) id j = 1 := by
    intro j
    simpa [twoJobTimes] using load_at_of_injective (twoJobTimes K) Function.injective_id j
  have hmin (A : Fin 2 → Fin 2) : 1 ≤ makespan (twoJobTimes K) A := by
    refine (show 1 ≤ twoJobTimes K 0 (A 0) from ?_).trans
      (processingTime_le_makespan hnonneg A 0)
    unfold twoJobTimes
    split
    · exact le_rfl
    · exact hK
  unfold optimum
  apply le_antisymm ?_ (le_ciInf hmin)
  rw [← makespan_of_constant_load (twoJobTimes K) id 1 hdiag]
  exact ciInf_le ⟨1, by rintro _ ⟨A, rfl⟩; exact hmin A⟩ id

private theorem load_crossed (K : ℝ) (j : Fin 2) : load (twoJobTimes K) Fin.rev j = K := by
  have hne : ∀ i : Fin 2, i ≠ Fin.rev i := by decide
  obtain ⟨i, rfl⟩ := Fin.rev_surjective j
  rw [load_at_of_injective _ Fin.rev_injective, twoJobTimes, ite_eq_right (hne i)]

/-- The crossed assignment, `Fin.rev`, puts both jobs on their other machine and has
makespan `K`. Moving either job alone would raise its cost from `K` to `K + 1`, so the
assignment is a pure Nash equilibrium.

Source: C. Chen, P. Giessler, A. Mamageishvili, M. Mihalák, and P. Penna,
[*Sequential Solutions in Machine Scheduling Games*](https://arxiv.org/abs/1611.04159v4), §1,
Example 1 (the crossed equilibrium). -/
theorem crossed_twoJobTimes (K : ℝ) :
    PotentialGame.IsPureNash (jobCost (twoJobTimes K)) Fin.rev ∧
      makespan (twoJobTimes K) Fin.rev = K := by
  refine ⟨(isPureNash_iff _ _).2 ?_, makespan_of_constant_load _ _ K (load_crossed K)⟩
  have hother : ∀ i j : Fin 2, j ≠ Fin.rev i → j = i := by decide
  intro i j hj
  have he := hother i j hj
  subst j
  rw [load_crossed, load_crossed, twoJobTimes, ite_eq_left rfl]
  linarith

/-- **Unbounded pure price of anarchy on unrelated machines.** For every real `K ≥ 1`
there is a nonnegative processing-time matrix for two jobs on two machines with optimal
makespan `1` and a pure Nash equilibrium of makespan `K`.

Source: C. Chen, P. Giessler, A. Mamageishvili, M. Mihalák, and P. Penna,
[*Sequential Solutions in Machine Scheduling Games*](https://arxiv.org/abs/1611.04159v4), §1,
Example 1 (the simultaneous pure equilibrium, not the sequential game). -/
theorem exists_twoJob_pureNash_makespan {K : ℝ} (hK : 1 ≤ K) :
    ∃ p : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ p i j) ∧ optimum p = 1 ∧
      ∃ A : Fin 2 → Fin 2, PotentialGame.IsPureNash (jobCost p) A ∧ makespan p A = K := by
  refine ⟨twoJobTimes K, ?_, optimum_twoJobTimes hK, Fin.rev, crossed_twoJobTimes K⟩
  intro i j
  unfold twoJobTimes
  split
  · exact zero_le_one
  · exact zero_le_one.trans hK

/-- No real constant bounds the ratio of a pure equilibrium's makespan to the
positive optimal makespan, even with two machines and two jobs.

Source: C. Chen, P. Giessler, A. Mamageishvili, M. Mihalák, and P. Penna,
[*Sequential Solutions in Machine Scheduling Games*](https://arxiv.org/abs/1611.04159v4), §1,
Example 1 and its consequence for the ordinary price of anarchy.

For the unrelated-machine construction the ratio is exactly `K`, hence can exceed any bound. -/
theorem exists_twoJob_pureNash_ratio_gt (bound : ℝ) :
    ∃ (p : Fin 2 → Fin 2 → ℝ) (A : Fin 2 → Fin 2),
      (∀ i j, 0 ≤ p i j) ∧ 0 < optimum p ∧
        PotentialGame.IsPureNash (jobCost p) A ∧ bound < makespan p A / optimum p := by
  obtain ⟨p, hp, hopt, A, hA, hcost⟩ := exists_twoJob_pureNash_makespan (le_max_left 1 (bound + 1))
  refine ⟨p, A, hp, hopt.symm ▸ zero_lt_one, hA, ?_⟩
  rw [hopt, div_one, hcost]
  linarith [le_max_right 1 (bound + 1)]

end MathlibExt.GameTheory.LoadBalancing.Unrelated
