/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Replicate
import Mathlib.Tactic

/-! # Catching up in approval count with group-constrained ballots -/

@[expose] public section
namespace MathlibExt.GameTheory.GroupedApprovalCatchup

open Finset

/-- **Legal groupwise veto schedule for new approval ballots.** Every added ballot supports
the target. Other candidates belong to disjoint groups. In each group a ballot may withhold
approval from at most one rival, approving all the others. A schedule of $m$ ballots is given
by one list per group, of length at most $m$. Its $j$th entry is the rival omitted on ballot
$j$, with no omission in trailing blank positions. Reordering ballots independently in a
group has no effect on final approval totals.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 223, ranks candidates by their numbers
of approvals. This groupwise restriction on the extra ballots is introduced here. -/
def Legal {G : Type*} {I : G → Type*} (m : ℕ) (veto : ∀ g, List (I g)) :=
  ∀ g, (veto g).length ≤ m

private theorem counts {I : Type*} [Fintype I] [DecidableEq I] (s : List I) :
    (∑ i, s.count i) = s.length := by
  induction s with
  | nil => simp
  | cons i s ih => simp [List.count_cons, sum_add_distrib, ih]

private theorem makeList {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℕ) :
    ∃ s : List I, (∀ i, s.count i=d i) ∧ s.length = ∑ i, d i := by
  classical
  let bag := ∑ i, Multiset.replicate (d i) i
  have cnt (i : I) : bag.count i=d i := by
    change Multiset.countAddMonoidHom i (∑ j, Multiset.replicate (d j) j) = _
    rw [map_sum]; simp [Multiset.count_replicate]
  have eq (i : I) : bag.toList.count i = d i := by
    rw [← Multiset.coe_count, Multiset.coe_toList, cnt]
  refine ⟨bag.toList, eq, ?_⟩; rw [← counts]; simp_rw [eq]

/-- **Feasibility of a prescribed approval lead.** Let the target have $s$ approvals and rival
$i$ of group $g$ have $b_{gi}$. For a desired integer lead $L≥0$, $m$ new constrained ballots
suffice exactly when in every group the sum of the deficits $\max(0,b_{gi}+L-s)$ is at most
$m$. At equality the target wins weakly if $L=0$, while $L=1$ demands a strict lead. The
construction assigns each rival exactly its deficit in vetoes and schedules different groups
in parallel. The original approval counts need not come from constrained ballots.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 223, defines ordinary approval totals.
The exact grouped-ballot feasibility test for arbitrary required lead is proved here. -/
theorem feasible {G : Type*} {I : G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (s L m : ℕ) (b : ∀ g, I g → ℕ) :
    (∃ v : ∀ g, List (I g), Legal m v ∧
      ∀ g i, b g i + (m - (v g).count i) + L ≤ s + m) ↔ ∀ g, (∑ i, (b g i + L - s)) ≤ m := by
  constructor
  · rintro ⟨v, legal, lead⟩ g
    have term (i : I g) : b g i + L - s ≤ (v g).count i := by
      have cap := (List.count_le_length (l := v g) (a := i)).trans (legal g)
      have t := lead g i; omega
    have h := sum_le_sum (s := univ) (fun i _ => term i); rw [counts] at h
    exact h.trans (legal g)
  · intro budgets
    have one (g : G) := makeList (fun i => b g i + L - s)
    choose v cnt len using one
    refine ⟨v, fun g => (len g).le.trans (budgets g), ?_⟩
    intro g i; have hi := List.count_le_length (l := v g) (a := i); have hm := budgets g
    rw [← len g] at hm; rw [cnt g i] at *; omega

/-- **The most expensive group determines the ballot threshold.** When the group set is
finite and nonempty, the least number of new ballots obtaining lead $L$ over every rival
is the maximum group deficit sum. This maximum is attained by a group even if all deficits
vanish. It is not in general the sum across groups, since a single voter can withhold one
approval independently in each group.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.6, p. 223, explains approval voting without
the grouping restriction. The sharp least electorate addition is proved here. -/
theorem threshold {G : Type*} [Finite G] [Nonempty G] {I : G → Type*} [∀ g, Fintype (I g)]
    [∀ g, DecidableEq (I g)] (s L : ℕ) (b : ∀ g, I g → ℕ) :
    ∃ g₀ : G, IsLeast {m : ℕ | ∃ v : ∀ g, List (I g), Legal m v ∧
      ∀ g i, b g i + (m - (v g).count i) + L ≤ s + m} (∑ i, (b g₀ i + L - s)) := by
  classical
  let := Fintype.ofFinite G
  let d := fun g => ∑ i, (b g i + L - s)
  obtain ⟨k, _, top⟩ := exists_max_image univ d univ_nonempty
  refine ⟨k, (feasible ..).2 (fun g => top g (mem_univ g)), ?_⟩
  intro m h; exact (feasible s L m b).1 h k

end MathlibExt.GameTheory.GroupedApprovalCatchup
