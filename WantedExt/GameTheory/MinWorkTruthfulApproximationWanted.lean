/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.MechanismDesign.TruthfulScheduling
public import MathlibExt.GameTheory.MechanismDesign.VCG

/-!
# MinWork is a truthful n-approximation for unrelated scheduling

For scheduling jobs on finitely many unrelated machines with private processing-time
vectors, the MinWork mechanism assigns each job to a machine of minimum reported time and
pays that machine the second-smallest reported time for the job (`minWork` with per-job
second-price payments `minWorkPayment`). Minimizing total work maximizes the negated total
cost, so MinWork is a Groves (VCG) mechanism with Clarke pivots: its allocation maximizes
reported welfare for negated-load valuations (`schedVal`), and each machine's payment is
the Clarke pivot (`schedPivot`) plus the others' reported welfare, with the pivot
independent of the machine's own report. Hence the mechanism is dominant-strategy
incentive compatible (`IsTruthful`), by the Vickrey–Clarke–Groves theorem. Its makespan is
at most `n` times the optimal makespan (`IsApproximate` with `n` the number of machines):
the total minimum work is at most the total work of an optimal schedule, which is at most
`n` times the optimal makespan.

## References

* Noam Nisan and Amir Ronen, "Algorithmic Mechanism Design", Games and Economic Behavior,
  2001.
* Ron Lavi, "Computationally Efficient Approximation Mechanisms", in Noam Nisan,
  Tim Roughgarden, Éva Tardos and Vijay V. Vazirani (eds.), Algorithmic Game Theory,
  Cambridge University Press, 2007.
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.GameTheory.MechanismDesign.TruthfulScheduling
open MathlibExt.GameTheory.MechanismDesign.VCG

/-- Valuation of machine `i` for allocation `a` at processing-time profile `t`: the negated
load, so maximizing social welfare is minimizing total work. -/
public noncomputable def schedVal {Machine Task : Type*} [Fintype Task] [DecidableEq Machine]
    (t : Machine → Task → ℝ) (i : Machine) (a : Task → Machine) : ℝ :=
  -load t a i

/-- Clarke pivot for machine `i` at profile `t`: the total per-task second price
`∑ j, min_{k ≠ i} t k j`, which does not depend on `i`'s own report. -/
public noncomputable def schedPivot {Machine Task : Type*} [Fintype Machine] [Fintype Task]
    [DecidableEq Machine] [Nonempty Machine] [Nontrivial Machine]
    (i : Machine) (t : Machine → Task → ℝ) : ℝ :=
  ∑ j, ((Finset.univ.erase i).image (fun k => t k j)).min'
    (Finset.image_nonempty.mpr
      (by obtain ⟨k, hk⟩ := exists_ne i
          exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩))

/-- **MinWork is a truthful n-approximation for unrelated scheduling.** For finitely many
machines and jobs with private processing-time vectors, the MinWork mechanism — each job to
a machine of minimum reported time (`minWork`), the winner of a job paid the second-smallest
reported time for it (`minWorkPayment`) — is a Groves (VCG) mechanism with Clarke pivots:
`minWork` maximizes reported welfare for negated-load valuations (`schedVal`), each
machine's payment is the Clarke pivot (`schedPivot`) plus the others' reported welfare, and
the pivot does not depend on the machine's own report. Hence MinWork is
dominant-strategy truthful (`IsTruthful`), by the Vickrey–Clarke–Groves theorem
(`isIncentiveCompatible_groves`). Its makespan is at most `n` times the optimal makespan
(`IsApproximate` with `n = Fintype.card Machine` the number of machines). At least two
machines are needed so that per-job second prices exist; processing times are nonnegative,
as the statement quantifies over nonnegative profiles. (Scheduling pays machines while VCG
charges agents, so the received `minWorkPayment` is the negated Groves charge for pivot
`-schedPivot`.)

Sources: Noam Nisan and Amir Ronen, "Algorithmic Mechanism Design", Games and Economic
Behavior, 2001; Ron Lavi, "Computationally Efficient Approximation Mechanisms", Algorithmic
Game Theory, Cambridge University Press, 2007. -/
public theorem_wanted isGroves_isTruthful_isApproximate_minWork {Machine Task : Type*}
    [Fintype Machine] [Fintype Task] [DecidableEq Machine] [DecidableEq Task]
    [Nonempty Machine] [Nontrivial Machine] :
    (∀ t : Machine → Task → ℝ, (∀ i j, 0 ≤ t i j) →
      (∀ a : Task → Machine, welfare (schedVal t) a ≤ welfare (schedVal t) (minWork t)) ∧
      (∀ i : Machine, minWorkPayment t i =
        schedPivot i t + othersWelfare (schedVal t) i (minWork t)) ∧
      (∀ i : Machine, ∀ b : Task → ℝ,
        schedPivot i (Function.update t i b) = schedPivot i t)) ∧
    IsTruthful (Machine := Machine) (Task := Task) minWork minWorkPayment ∧
      IsApproximate (Machine := Machine) (Task := Task) (Fintype.card Machine : ℝ) minWork

end

end MetaMathlibExt
