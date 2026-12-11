/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Participatory budgeting with approval ballots and project costs

A participatory budgeting instance has a finite set of `n` voters, projects with positive costs,
a positive budget `L` and an approval ballot `A i` for each voter `i`. An outcome `W` is feasible
when its total cost is at most `L`. A nonempty group `N'` of voters is `T`-cohesive when every
member approves every project of `T` and `cost(T) / L ≤ |N'| / n`; an outcome satisfies
extended justified representation (EJR) when every `T`-cohesive group has a member `i` with
`|A i ∩ W| ≥ |T|`. For real utilities `u i p`, a nonempty group is `(α, T)`-cohesive, for
`α : P → [0, 1]`, when `cost(T) / L ≤ |N'| / n` and `u i p ≥ α p` for all its members `i` and
all `p ∈ T`; EJR then asks for a member with `∑_{p ∈ W} u i p ≥ ∑_{p ∈ T} α p`, and EJR up to one
project for a member who either meets this or exceeds it after adding some project. For approval
utilities the three notions coincide, and with unit costs and `L = k` feasibility, cohesiveness and
EJR become those of approval committee elections with committee size `k`.

## Main definitions

* `PBInstance V P`: a participatory budgeting instance.
* `PBInstance.IsFeasibleOutcome`, `PBInstance.IsCohesiveGroup`,
  `PBInstance.SatisfiesApprovalEJR`: feasible outcomes, `T`-cohesive groups and EJR.
* `PBInstance.IsAlphaCohesiveGroup`, `PBInstance.SatisfiesAdditiveEJR`,
  `PBInstance.SatisfiesAdditiveEJRUpToOne`: `(α, T)`-cohesive groups, EJR and EJR up to one
  project for additive utilities.
* `approvalUtility A`: the approval utilities `u i p = 1` if `p ∈ A i` and `0` otherwise.

## Main results

* `PBInstance.satisfiesAdditiveEJR_approvalUtility_iff`:
  **For approval utilities the EJR notions coincide**.
* `PBInstance.unitCost_committeeElection`:
  **Unit costs give approval committee elections**.
* `PBInstance.emptyGroup_conditions`: the empty group meets every other cohesiveness condition,
  while it has no member to meet an EJR requirement.

## Implementation notes

Voters form a finite type `V`, so `n = Fintype.card V`; projects form a type `P`, and ballots,
outcomes and the sets `T` are finite sets of projects, as in
`MathlibExt.GameTheory.SocialChoice.ApprovalCommittee`. Groups of voters are nonempty, as for
`N' = T = ∅` the other cohesiveness conditions hold vacuously while no member could meet the EJR
requirement (`emptyGroup_conditions`). The EJR predicates are defined for every set `W` of
projects, feasible or not. Utilities are arbitrary real functions, and `α` is a real function, which
`IsAlphaCohesiveGroup` requires to take values in `[0, 1]`.

Peters, Pierczyński and Skowron take an election `(N, C, b, cost, {u_i})` with `N = [n]`, a budget
`b ∈ ℚ≥0`, costs `cost : C → ℚ≥0` and additive utilities `u_i : C → ℚ≥0` with
`∑_{i ∈ N} u_i(c) > 0` for every `c`, approval utilities being the case `u_i(c) ∈ {0, 1}` with
approval sets `A(i) = {c : u_i(c) = 1}` (v2, Section 2).
Their EJR axioms (v2, Definitions 2–5) are properties of rules, for groups `S ⊆ N` with no
nonemptiness condition; the proof of their Theorem 2 takes a nonempty group. In v1 the budget is
normalized to `1` and costs lie in `ℚ₊`, and Definition 4 is EJR up to one project with the
extra project ranging over all of `C`, as here; v2 (Definition 5 and Footnote 9) requires the
extra project to lie in `T`.

## References

* D. Peters, G. Pierczyński and P. Skowron, *Proportional participatory budgeting with additive
  utilities*, NeurIPS 2021, in the numbering of arXiv:2008.13276v1 (2020) and v2 (2022), the
  versions read: Section 2 and Section 3.1 (Definitions 2–5).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ParticipatoryBudgeting

open Finset

/-- **Participatory budgeting instance.** For a type `V` of voters and a type `P` of projects,
a cost `cost p > 0` for each project `p`, a budget `budget > 0` and an approval ballot
`ballot i`, a finite set of projects, for each voter `i`.

Source: introduced here, for the election `(N, C, b, cost, {u_i})` of D. Peters, G. Pierczyński and
P. Skowron, *Proportional participatory budgeting with additive utilities*, arXiv:2008.13276v2
(Section 2), with approval sets `A(i)` in place of approval utilities, which is stated there for
`N = [n]`, a budget `b ∈ ℚ≥0`, costs `cost : C → ℚ≥0` and utilities `u_i : C → ℚ≥0` with
`∑_{i ∈ N} u_i(c) > 0` for every `c`, approval utilities being those with `u_i(c) ∈ {0, 1}` and
`A(i) = {c : u_i(c) = 1}`. -/
structure PBInstance (V P : Type*) where
  /-- The cost of each project. -/
  cost : P → ℝ
  /-- The budget. -/
  budget : ℝ
  /-- The approval ballot of each voter. -/
  ballot : V → Finset P
  /-- Every project has positive cost. -/
  cost_pos : ∀ p, 0 < cost p
  /-- The budget is positive. -/
  budget_pos : 0 < budget

variable {V P : Type*}

namespace PBInstance

/-- **Feasible outcome.** For a participatory budgeting instance `I`, a finite set `W` of projects
is a feasible outcome when `∑_{p ∈ W} I.cost p ≤ I.budget`.

Source: introduced here, for the feasible sets of D. Peters, G. Pierczyński and P. Skowron,
arXiv:2008.13276v2 (Section 2: `W ⊆ C` is feasible if `cost(W) ≤ b`), which is stated there for a
budget `b ∈ ℚ≥0` and costs in `ℚ≥0`. -/
def IsFeasibleOutcome (I : PBInstance V P) (W : Finset P) : Prop :=
  ∑ p ∈ W, I.cost p ≤ I.budget

variable [Fintype V]

/-- **Cohesive group.** For a participatory budgeting instance `I` with finitely many voters,
`n = Fintype.card V`, a finite set `N'` of voters is `T`-cohesive, for a finite set `T` of
projects, when `N'` is nonempty, `T ⊆ I.ballot i` for every `i ∈ N'`, and

`(∑_{p ∈ T} I.cost p) / I.budget ≤ |N'| / n`.

Source: introduced here, for the `T`-cohesive groups of D. Peters, G. Pierczyński and
P. Skowron, arXiv:2008.13276v2 (Section 3.1, Definition 3), which is stated there for every group
`S ⊆ [n]`, with `|S| / n ≥ cost(T) / b` and `T ⊆ ⋂_{i ∈ S} A(i)`, a budget `b ∈ ℚ≥0` and costs in
`ℚ≥0`. -/
def IsCohesiveGroup (I : PBInstance V P) (N' : Finset V) (T : Finset P) : Prop :=
  N'.Nonempty ∧ (∀ i ∈ N', T ⊆ I.ballot i) ∧
    (∑ p ∈ T, I.cost p) / I.budget ≤ (N'.card : ℝ) / Fintype.card V

/-- **`(α, T)`-cohesive group.** For a participatory budgeting instance `I` with finitely many
voters, `n = Fintype.card V`, utilities `u : V → P → ℝ` and `α : P → ℝ`, a finite set `N'` of
voters is `(α, T)`-cohesive, for a finite set `T` of projects, when `N'` is nonempty,
`0 ≤ α p ≤ 1` for every project `p`,

`(∑_{p ∈ T} I.cost p) / I.budget ≤ |N'| / n`,

and `α p ≤ u i p` for every `i ∈ N'` and `p ∈ T`.

Source: introduced here, for the `(α, T)`-cohesive groups of D. Peters, G. Pierczyński and
P. Skowron, arXiv:2008.13276v2 (Section 3.1, Definition 4), which is stated there for every group
`S ⊆ [n]`, `α : C → [0, 1]`, a budget `b ∈ ℚ≥0`, costs in `ℚ≥0` and utilities
`u_i : C → ℚ≥0`. -/
def IsAlphaCohesiveGroup (I : PBInstance V P) (u : V → P → ℝ) (α : P → ℝ) (N' : Finset V)
    (T : Finset P) : Prop :=
  N'.Nonempty ∧ (∀ p, 0 ≤ α p ∧ α p ≤ 1) ∧
    (∑ p ∈ T, I.cost p) / I.budget ≤ (N'.card : ℝ) / Fintype.card V ∧
    ∀ i ∈ N', ∀ p ∈ T, α p ≤ u i p

/-- **Extended justified representation for additive utilities.** For a participatory budgeting
instance `I` with finitely many voters and utilities `u : V → P → ℝ`, a finite set `W` of
projects satisfies EJR when for every `α : P → ℝ`, every finite set `T` of projects and every
`(α, T)`-cohesive group `N'` there is `i ∈ N'` with

`∑_{p ∈ T} α p ≤ ∑_{p ∈ W} u i p`.

Source: introduced here, for extended justified representation of D. Peters, G. Pierczyński and
P. Skowron, arXiv:2008.13276v2 (Section 3.1, Definition 4), which is stated there for the outcomes
of a rule, a budget `b ∈ ℚ≥0`, costs in `ℚ≥0` and utilities `u_i : C → ℚ≥0`. -/
def SatisfiesAdditiveEJR (I : PBInstance V P) (u : V → P → ℝ) (W : Finset P) : Prop :=
  ∀ (α : P → ℝ) (T : Finset P) (N' : Finset V), I.IsAlphaCohesiveGroup u α N' T →
    ∃ i ∈ N', ∑ p ∈ T, α p ≤ ∑ p ∈ W, u i p

variable [DecidableEq P]

/-- **Extended justified representation for approval utilities.** For a participatory budgeting
instance `I` with finitely many voters, a finite set `W` of projects satisfies EJR when for every
finite set `T` of projects and every `T`-cohesive group `N'` there is `i ∈ N'` with
`|T| ≤ |I.ballot i ∩ W|`.

Source: introduced here, for extended justified representation for approval-based elections of
D. Peters, G. Pierczyński and P. Skowron, arXiv:2008.13276v2 (Section 3.1, Definition 3), which is
stated there for the outcomes of a rule, a budget `b ∈ ℚ≥0` and costs in `ℚ≥0`. -/
def SatisfiesApprovalEJR (I : PBInstance V P) (W : Finset P) : Prop :=
  ∀ (T : Finset P) (N' : Finset V), I.IsCohesiveGroup N' T →
    ∃ i ∈ N', T.card ≤ (I.ballot i ∩ W).card

/-- **Extended justified representation up to one project.** For a participatory budgeting
instance `I` with finitely many voters and utilities `u : V → P → ℝ`, a finite set `W` of projects
satisfies EJR up to one project when for every `α : P → ℝ`, every finite set `T` of projects and
every `(α, T)`-cohesive group `N'` there is `i ∈ N'` with

`∑_{p ∈ T} α p ≤ ∑_{p ∈ W} u i p` or `∑_{p ∈ T} α p < ∑_{p ∈ W ∪ {q}} u i p`

for some project `q`.

Source: introduced here, for extended justified representation (up to one project) of D. Peters,
G. Pierczyński and P. Skowron, arXiv:2008.13276v1 (Section 3.1, Definition 4), which is stated
there for the outcomes of a rule, the budget `1`, costs in `ℚ₊`, utilities `u_i : C → [0, 1]` and
an extra project `a` ranging over all of `C`. -/
def SatisfiesAdditiveEJRUpToOne (I : PBInstance V P) (u : V → P → ℝ) (W : Finset P) : Prop :=
  ∀ (α : P → ℝ) (T : Finset P) (N' : Finset V), I.IsAlphaCohesiveGroup u α N' T →
    ∃ i ∈ N', ∑ p ∈ T, α p ≤ ∑ p ∈ W, u i p ∨
      ∃ q : P, ∑ p ∈ T, α p < ∑ p ∈ insert q W, u i p

end PBInstance

/-- **Approval utilities.** For approval ballots `A : V → Finset P`, the utility of project `p`
for voter `i` is `1` if `p ∈ A i` and `0` otherwise.

Source: introduced here, for the approval utilities of D. Peters, G. Pierczyński and P. Skowron,
arXiv:2008.13276v2 (Section 2), which are given there by `u_i(c) ∈ {0, 1}`, with approval set
`A(i) = {c : u_i(c) = 1}`. -/
def approvalUtility [DecidableEq P] (A : V → Finset P) (i : V) (p : P) : ℝ :=
  if p ∈ A i then 1 else 0

/-- **Total approval utility counts approved projects.**
Let $A_i$ be voter $i$'s finite approval ballot and let $W$ be a finite set of projects.
Write $u_i(p)=1$ if $p\in A_i$ and $u_i(p)=0$ otherwise. Then
$\sum_{p\in W}u_i(p)=|A_i\cap W|$.

Source: D. Peters, G. Pierczyński and P. Skowron, arXiv:2008.13276v2, §3.1 after Definition 3,
for $u_i(T)=|T|$ when a member of a $T$-cohesive group approves all of $T$. The identity for
arbitrary $W$ follows by counting the approved projects in $W$. -/
theorem sum_approvalUtility [DecidableEq P] (A : V → Finset P) (i : V) (W : Finset P) :
    ∑ p ∈ W, approvalUtility A i p = ((A i ∩ W).card : ℝ) := by
  simp only [approvalUtility]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]

namespace PBInstance

variable [Fintype V] [DecidableEq P]

/-- **Approval EJR agrees with both additive EJR axioms.**
In a participatory budgeting instance with finitely many voters, positive real project costs
and positive real budget, let $W$ be any finite set of projects. Give each voter utility one
for an approved project and zero otherwise. Then $W$ satisfies additive extended justified
representation (EJR) if and only if it satisfies additive EJR up to one project, and if and only
if it satisfies approval EJR. The extra project may be any project.

Source: D. Peters, G. Pierczyński and P. Skowron, arXiv:2008.13276v1, §3.1 after Definition 4:
approval EJR and EJR up to one project coincide for rules with unit budget, with the extra
project drawn from the whole project set. The statement here concerns individual outcomes.

Source: D. Peters, G. Pierczyński and P. Skowron, arXiv:2008.13276v2, §3.1 after Definition 5:
the related equivalence for rules takes the extra project from the comparison set. -/
theorem satisfiesAdditiveEJR_approvalUtility_iff (I : PBInstance V P) (W : Finset P) :
    (I.SatisfiesAdditiveEJR (approvalUtility I.ballot) W ↔
      I.SatisfiesAdditiveEJRUpToOne (approvalUtility I.ballot) W) ∧
    (I.SatisfiesAdditiveEJR (approvalUtility I.ballot) W ↔ I.SatisfiesApprovalEJR W) := by
  have h1 : I.SatisfiesApprovalEJR W → I.SatisfiesAdditiveEJR (approvalUtility I.ballot) W := by
    rintro hE α T N' ⟨hne, hα, hcost, hu⟩
    classical
    set T' := T.filter fun p => 0 < α p with hT'
    have happ : ∀ i ∈ N', T' ⊆ I.ballot i := by
      intro i hi p hp
      rw [Finset.mem_filter] at hp
      have h := hu i hi p hp.1
      by_contra hpa
      simp only [approvalUtility, hpa, ↓reduceIte] at h
      linarith [hp.2]
    have hcost' : (∑ p ∈ T', I.cost p) / I.budget ≤ (N'.card : ℝ) / Fintype.card V := by
      refine le_trans (div_le_div_of_nonneg_right ?_ I.budget_pos.le) hcost
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun p _ _ => (I.cost_pos p).le
    obtain ⟨i, hi, hcard⟩ := hE T' N' ⟨hne, happ, hcost'⟩
    refine ⟨i, hi, ?_⟩
    rw [sum_approvalUtility]
    calc ∑ p ∈ T, α p = ∑ p ∈ T', α p := by
          rw [hT', Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs with h
          · rfl
          · exact le_antisymm (not_lt.1 h) (hα p).1
      _ ≤ ∑ _p ∈ T', (1 : ℝ) := Finset.sum_le_sum fun p _ => (hα p).2
      _ = T'.card := by simp
      _ ≤ (I.ballot i ∩ W).card := by exact_mod_cast hcard
  have h2 : I.SatisfiesAdditiveEJR (approvalUtility I.ballot) W →
      I.SatisfiesAdditiveEJRUpToOne (approvalUtility I.ballot) W := fun h α T N' hc =>
    (h α T N' hc).imp fun _ ⟨hi, h⟩ => ⟨hi, Or.inl h⟩
  have h3 : I.SatisfiesAdditiveEJRUpToOne (approvalUtility I.ballot) W →
      I.SatisfiesApprovalEJR W := by
    rintro h T N' ⟨hne, happ, hcost⟩
    have hc : I.IsAlphaCohesiveGroup (approvalUtility I.ballot)
        (fun p => if p ∈ T then 1 else 0) N' T := by
      refine ⟨hne, fun p => ?_, hcost, fun i hi p hp => ?_⟩
      · dsimp only
        split_ifs <;> norm_num
      · simp [approvalUtility, hp, happ i hi hp]
    obtain ⟨i, hi, hor⟩ := h _ T N' hc
    have hsum : ∑ p ∈ T, (if p ∈ T then (1 : ℝ) else 0) = T.card := by
      rw [Finset.sum_boole, Finset.filter_true_of_mem fun _ h => h]
    refine ⟨i, hi, ?_⟩
    rcases hor with h' | ⟨q, h'⟩
    · rw [hsum, sum_approvalUtility] at h'
      exact_mod_cast h'
    · rw [hsum, sum_approvalUtility] at h'
      have hle : (I.ballot i ∩ insert q W).card ≤ (I.ballot i ∩ W).card + 1 :=
        calc (I.ballot i ∩ insert q W).card ≤ (insert q (I.ballot i ∩ W)).card := by
              refine Finset.card_le_card fun x hx => ?_
              simp only [Finset.mem_inter, Finset.mem_insert] at hx ⊢
              tauto
          _ ≤ (I.ballot i ∩ W).card + 1 := Finset.card_insert_le _ _
      have hlt : T.card < (I.ballot i ∩ insert q W).card := by exact_mod_cast h'
      omega
  exact ⟨⟨h2, fun h => h1 (h3 h)⟩, ⟨fun h => h3 (h2 h), h1⟩⟩

/-- **EJR with unit project costs.**
In a participatory budgeting instance with $n$ voters and finitely many projects, let $A_i$
be voter $i$'s approval ballot. Suppose each project costs one and the budget is a natural
number $k$. For a project set $W$, a project set $T$ and a voter group $S$:

1. $W$ is feasible if and only if $|W|\le k$.
2. $S$ is $T$-cohesive if and only if it is nonempty, every member approves every project in
   $T$, and $|T|n\le k|S|$.
3. $W$ satisfies approval EJR if and only if, for every natural number $\ell$ and every nonempty
   voter group $S$ with $\ell n\le k|S|$ and $|\bigcap_{i\in S}A_i|\ge\ell$, some member $i$
   of $S$ has $|A_i\cap W|\ge\ell$.
4. If $n>0$, every $W$ satisfying approval EJR provides justified representation for these
   ballots and committee size $k$ (`ApprovalCommittee.ProvidesJR`).

Source: D. Peters, G. Pierczyński and P. Skowron, arXiv:2008.13276v2, §2, “Committee elections”,
for item 1, and §3.1, Definition 2, for the size and common-approval conditions of item 3. The
source considers every voter group; items 2–4 are derived here with the nonemptiness shown. -/
theorem unitCost_committeeElection [Fintype P] (I : PBInstance V P) {k : ℕ}
    (hc : ∀ p, I.cost p = 1) (hk : I.budget = k) :
    (∀ W : Finset P, I.IsFeasibleOutcome W ↔ W.card ≤ k) ∧
    (∀ (N' : Finset V) (T : Finset P), I.IsCohesiveGroup N' T ↔
      N'.Nonempty ∧ (∀ i ∈ N', T ⊆ I.ballot i) ∧ T.card * Fintype.card V ≤ k * N'.card) ∧
    (∀ W : Finset P, I.SatisfiesApprovalEJR W ↔
      ∀ (ℓ : ℕ) (S : Finset V), S.Nonempty → ℓ * Fintype.card V ≤ k * S.card →
        ℓ ≤ (S.inf I.ballot).card → ∃ i ∈ S, ℓ ≤ (I.ballot i ∩ W).card) ∧
    (0 < Fintype.card V → ∀ W : Finset P, I.SatisfiesApprovalEJR W →
      ApprovalCommittee.ProvidesJR I.ballot k W) := by
  have hk0 : (0 : ℝ) < k := hk ▸ I.budget_pos
  have hsum : ∀ T : Finset P, ∑ p ∈ T, I.cost p = T.card := fun T => by simp [hc]
  have hn : ∀ N' : Finset V, N'.Nonempty → (0 : ℝ) < Fintype.card V := fun N' hne => by
    obtain ⟨i, -⟩ := hne
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hcoh : ∀ (N' : Finset V) (T : Finset P), I.IsCohesiveGroup N' T ↔
      N'.Nonempty ∧ (∀ i ∈ N', T ⊆ I.ballot i) ∧ T.card * Fintype.card V ≤ k * N'.card := by
    intro N' T
    unfold IsCohesiveGroup
    rw [hsum, hk]
    constructor
    · rintro ⟨hne, happ, h⟩
      rw [div_le_div_iff₀ hk0 (hn N' hne)] at h
      refine ⟨hne, happ, ?_⟩
      have h' : (T.card : ℝ) * Fintype.card V ≤ k * N'.card := by linarith
      exact_mod_cast h'
    · rintro ⟨hne, happ, h⟩
      refine ⟨hne, happ, ?_⟩
      rw [div_le_div_iff₀ hk0 (hn N' hne)]
      have h' : (T.card : ℝ) * Fintype.card V ≤ k * N'.card := by exact_mod_cast h
      linarith
  refine ⟨fun W => ?_, hcoh, fun W => ?_, ?_⟩
  · unfold IsFeasibleOutcome
    rw [hsum, hk]
    exact Nat.cast_le
  · constructor
    · intro hE ℓ S hS hℓ hcard
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
      obtain ⟨i, hi, h⟩ := hE T S ((hcoh S T).2
        ⟨hS, fun i hi => hTsub.trans (Finset.inf_le hi), hTcard ▸ hℓ⟩)
      exact ⟨i, hi, hTcard ▸ h⟩
    · intro h T N' hc'
      obtain ⟨hne, happ, hle⟩ := (hcoh N' T).1 hc'
      exact h T.card N' hne hle (Finset.card_le_card (Finset.le_inf happ))
  · rintro hpos W hE ⟨N, hN, ⟨c, hcN⟩, hdis⟩
    have hne : N.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      simp at hN
      omega
    obtain ⟨i, hi, h⟩ := hE {c} N ((hcoh N {c}).2
      ⟨hne, fun i hi => Finset.singleton_subset_iff.2 (hcN i hi), by simpa using hN⟩)
    have hnon : (I.ballot i ∩ W).Nonempty := by
      rw [← Finset.card_pos]
      simpa using h
    rw [Finset.disjoint_iff_inter_eq_empty.1 (hdis i hi)] at hnon
    exact Finset.not_nonempty_empty hnon

/-- **An empty group and an empty project set give no EJR witness.**
In a participatory budgeting instance with finitely many voters, take both the voter group and
the comparison project set to be empty. For arbitrary real utilities and real project thresholds,
the cost-share inequality reads $0\le 0$, and the common-approval and utility lower-bound tests
on members are vacuous. This does not assert that the thresholds lie in $[0,1]$. For any finite
outcome there is no member of the empty group witnessing either the approval-cardinality bound
or the additive-utility bound.

Source: derived here from the empty sum and the absence of a member of the empty group. -/
theorem emptyGroup_conditions (I : PBInstance V P) (u : V → P → ℝ) (α : P → ℝ) (W : Finset P) :
    ((∀ i ∈ (∅ : Finset V), (∅ : Finset P) ⊆ I.ballot i) ∧
      (∑ p ∈ (∅ : Finset P), I.cost p) / I.budget ≤ ((∅ : Finset V).card : ℝ) / Fintype.card V ∧
      ∀ i ∈ (∅ : Finset V), ∀ p ∈ (∅ : Finset P), α p ≤ u i p) ∧
    (¬ ∃ i ∈ (∅ : Finset V), (∅ : Finset P).card ≤ (I.ballot i ∩ W).card) ∧
    ¬ ∃ i ∈ (∅ : Finset V), ∑ p ∈ (∅ : Finset P), α p ≤ ∑ p ∈ W, u i p := by
  simp

end PBInstance

end MathlibExt.GameTheory.SocialChoice.ParticipatoryBudgeting
