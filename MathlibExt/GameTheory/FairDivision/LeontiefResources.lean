/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Pointwise
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The Leontief multi-resource allocation model

Agents form a finite type `ι` and divisible resources a finite type `ρ`, each resource with total
amount `1`. A task of agent `i` needs the fraction `D i r ≥ 0` of resource `r`, not all of them
zero (`TaskDemands`). Dividing by the largest of them gives the normalized demands
`d i r = D i r / max_r' D i r'`, which lie in `[0, 1]` and equal `1` exactly on the agent's
dominant resources. An allocation gives agent `i` the fraction `A i r ≥ 0` of resource `r`, the
fractions of each resource summing to at most `1` (`ResourceAllocation`). Preferences are
Leontief: an agent values a bundle `a` by the largest `y ≥ 0` with `a r ≥ y * d i r` for every
`r` (`TaskDemands.utility`). A mechanism maps reported task demands to an allocation
(`AllocationMechanism`); sharing incentive, envy-freeness, Pareto optimality, strategyproofness,
group strategyproofness, resource monotonicity and population monotonicity are properties of
mechanisms.

## Main definitions

* `TaskDemands ι ρ`: the agents' task demand vectors.
* `TaskDemands.normalized`, `TaskDemands.IsDominant`: normalized demands, dominant resources.
* `TaskDemands.utility`: the Leontief utility of a bundle.
* `TaskDemands.taskCount`: the number of tasks an agent can run with given absolute amounts.
* `ResourceAllocation ι ρ`, `ResourceAllocation.IsNonWasteful`: allocations, non-wasteful ones.
* `AllocationMechanism ι ρ` and its properties `SharingIncentive`, `EnvyFree`, `ParetoOptimal`,
  `Strategyproof`, `GroupStrategyproof`, `ResourceMonotone` and `PopulationMonotone`.

## Main results

* `TaskDemands.normalized_spec`: normalized demands lie in `[0, 1]`, equal `1` exactly on the
  dominant resources, and every agent has a dominant resource.
* `TaskDemands.utility_spec`: on a bundle with nonnegative entries the utility is a maximum, and
  for `y ≥ 0` the bundle `y • d i` has utility `y`.
* `TaskDemands.taskCount_eq_utility_div`: in absolute units, with totals `Ω r > 0`, the number of
  tasks is the utility divided by `max_r D i r > 0`.

## Implementation notes

The utility and the number of tasks are suprema, read as `0` when no `y ≥ 0` qualifies, which
happens only for bundles with a negative entry; `TaskDemands.utility_spec` shows that on bundles
with nonnegative entries the supremum is attained. A mechanism takes the task demands as
reported, as fractions of the totals; Parkes, Procaccia and Shah feed mechanisms the normalized
demands, which the reported demands determine. Resource monotonicity compares two systems with
totals `Ω ≤ Ω'`: absolute task demands `δ` give the fractions `δ i r / Ω r`
(`TaskDemands.ofAbsolute`), and the number of tasks is measured in absolute units. Population
monotonicity compares populations, so it is a property of a family of mechanisms, one for each
finite set of agents drawn from `ι`.

## References

* A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica, *Dominant resource
  fairness: fair allocation of multiple resource types*, 8th USENIX Symposium on Networked
  Systems Design and Implementation (NSDI 11), 2011, Sections 3 and 4.
* D. C. Parkes, A. D. Procaccia and N. Shah, *Beyond dominant resource fairness: extensions,
  limitations, and indivisibilities*, ACM Transactions on Economics and Computation 3(1),
  Article 3 (2015), Sections 2.1–2.3 and 3.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Pointwise

namespace MathlibExt.GameTheory.FairDivision.Leontief

variable {ι ρ : Type*}

/-! ### Leontief levels -/

-- The largest `y ≥ 0` with `y * w r ≤ a r` for every `r`, read as `0` when there is none: the
-- number of copies of the proportions `w` that the bundle `a` holds.
noncomputable def leontiefLevel (w a : ρ → ℝ) : ℝ :=
  sSup {y : ℝ | 0 ≤ y ∧ ∀ r, y * w r ≤ a r}

-- The set of levels is closed.
private theorem isClosed_levels (w a : ρ → ℝ) :
    IsClosed {y : ℝ | 0 ≤ y ∧ ∀ r, y * w r ≤ a r} := by
  have : {y : ℝ | 0 ≤ y ∧ ∀ r, y * w r ≤ a r} =
      {y : ℝ | 0 ≤ y} ∩ ⋂ r, {y : ℝ | y * w r ≤ a r} := by
    ext y; simp
  rw [this]
  exact (isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun r => isClosed_le (continuous_id.mul continuous_const) continuous_const)

-- If some proportion is positive, the levels are bounded above.
private theorem bddAbove_levels {w : ρ → ℝ} {r₀ : ρ} (hr₀ : 0 < w r₀) (a : ρ → ℝ) :
    BddAbove {y : ℝ | 0 ≤ y ∧ ∀ r, y * w r ≤ a r} :=
  ⟨a r₀ / w r₀, fun _ hy => (le_div_iff₀ hr₀).2 (hy.2 r₀)⟩

-- With a positive proportion and a bundle with nonnegative entries, the level is the largest
-- element of the set of levels.
private theorem isGreatest_leontiefLevel {w : ρ → ℝ} {r₀ : ρ} (hr₀ : 0 < w r₀) {a : ρ → ℝ}
    (ha : ∀ r, 0 ≤ a r) :
    IsGreatest {y : ℝ | 0 ≤ y ∧ ∀ r, y * w r ≤ a r} (leontiefLevel w a) := by
  have hne : ({y : ℝ | 0 ≤ y ∧ ∀ r, y * w r ≤ a r}).Nonempty :=
    ⟨0, le_rfl, fun r => by simpa using ha r⟩
  exact ⟨(isClosed_levels w a).csSup_mem hne (bddAbove_levels hr₀ a),
    fun y hy => le_csSup (bddAbove_levels hr₀ a) hy⟩

-- The bundle `y • w`, with `y ≥ 0` and a positive proportion, has level `y`.
private theorem leontiefLevel_smul {w : ρ → ℝ} {r₀ : ρ} (hr₀ : 0 < w r₀) {y : ℝ} (hy : 0 ≤ y) :
    leontiefLevel w (fun r => y * w r) = y := by
  refine IsGreatest.csSup_eq ⟨⟨hy, fun r => le_rfl⟩, fun z hz => ?_⟩
  exact le_of_mul_le_mul_right (hz.2 r₀) hr₀

/-! ### Task demands -/

/-- **Task demands of the Leontief multi-resource allocation model.** There are agents `i ∈ ι`
and divisible resources `r ∈ ρ`, each resource with total amount `1`. A task of agent `i` needs
the fraction `D i r ≥ 0` of resource `r`, and for every agent not all of these fractions are
zero. Tasks are divisible. Read as amounts of resources with other totals, the same data are
absolute task demands.

Source: introduced here, for the demand vectors of Parkes, Procaccia and Shah, ACM Transactions
on Economics and Computation 3(1), Article 3 (2015), Section 2.1 (the authors' copy of the journal
version, the version read), and of Ghodsi, Zaharia, Hindman, Konwinski, Shenker and Stoica,
NSDI 2011, Section 4, which are stated there for agents `1, …, n` and a set of `m` resources. -/
structure TaskDemands (ι ρ : Type*) where
  /-- The fraction of resource `r` one task of agent `i` needs. -/
  demand : ι → ρ → ℝ
  /-- Every fraction is nonnegative. -/
  demand_nonneg : ∀ i r, 0 ≤ demand i r
  /-- No agent's demand vector is zero. -/
  demand_ne_zero : ∀ i, demand i ≠ 0

namespace TaskDemands

variable (D : TaskDemands ι ρ)

-- The largest fraction of a resource that one task of agent `i` needs.
noncomputable def maxDemand (i : ι) : ℝ := ⨆ r, D.demand i r

/-- **Normalized demand in the Leontief model.** For task demands `D`, the normalized demand of
agent `i` for resource `r` is `d i r = D i r / max_r' D i r'`, the fraction of the resource
divided by the largest fraction of a resource that one task of the agent needs.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 2.1 (the authors' copy of the journal version, the version read). -/
noncomputable def normalized (i : ι) (r : ρ) : ℝ := D.demand i r / D.maxDemand i

/-- **Dominant resource in the Leontief model.** A resource `r` is a dominant resource of agent
`i` when one task of the agent needs at least as large a fraction of `r` as of any other
resource: `D i r' ≤ D i r` for every `r'`.

Source: Ghodsi, Zaharia, Hindman, Konwinski, Shenker and Stoica, *Dominant resource fairness: fair
allocation of multiple resource types*, NSDI 2011, Section 4 and footnote 1; Parkes, Procaccia and
Shah, ACM Transactions on Economics and Computation 3(1), Article 3 (2015), Section 2.1 (the
authors' copy of the journal version, the version read). -/
def IsDominant (i : ι) (r : ρ) : Prop := ∀ r', D.demand i r' ≤ D.demand i r

/-- **Leontief utility.** For task demands `D` with normalized demands `d`, agent `i` values a
bundle `a`, which holds the fraction `a r` of each resource `r`, at
`u i a = sup {y ≥ 0 : a r ≥ y * d i r for every r}`, the supremum being read as `0` when no
`y ≥ 0` qualifies.

Source: introduced here, for the Leontief utility of Parkes, Procaccia and Shah, ACM Transactions
on Economics and Computation 3(1), Article 3 (2015), Section 2.2 (the authors' copy of the
journal version, the version read), which is stated there as a maximum over `y ∈ ℝ₊`, for the
allocation vectors of agents. -/
noncomputable def utility (i : ι) (a : ρ → ℝ) : ℝ := leontiefLevel (D.normalized i) a

/-- **Number of tasks in absolute units.** For absolute task demands `δ`, where one task of agent
`i` needs the amount `δ i r ≥ 0` of resource `r`, the number of tasks agent `i` can run with the
absolute amounts `a r` of the resources is `t i a = sup {y ≥ 0 : a r ≥ y * δ i r for every r}`,
read as `0` when no `y ≥ 0` qualifies.

Source: introduced here, for resource monotonicity, "if more resources are added to the system,
none of the allocations of the existing users should decrease", of Ghodsi, Zaharia, Hindman,
Konwinski, Shenker and Stoica, NSDI 2011, Section 3, which is stated there in words, and their
counts of tasks per user in Section 4.1. -/
noncomputable def taskCount (i : ι) (a : ρ → ℝ) : ℝ := leontiefLevel (D.demand i) a

-- Absolute task demands `δ` in a system with totals `Ω r > 0` give the fractions `δ i r / Ω r`.
noncomputable def ofAbsolute (δ : TaskDemands ι ρ) (Ω : ρ → ℝ) (hΩ : ∀ r, 0 < Ω r) :
    TaskDemands ι ρ where
  demand i r := δ.demand i r / Ω r
  demand_nonneg i r := div_nonneg (δ.demand_nonneg i r) (hΩ r).le
  demand_ne_zero i h := δ.demand_ne_zero i <| funext fun r => by
    have := congrFun h r
    simp only [Pi.zero_apply, div_eq_zero_iff] at this
    exact this.resolve_right (hΩ r).ne'

-- Task demands `D`, as fractions of totals `Ω r > 0`, give the absolute amounts `Ω r * D i r`.
noncomputable def toAbsolute (Ω : ρ → ℝ) (hΩ : ∀ r, 0 < Ω r) : TaskDemands ι ρ where
  demand i r := Ω r * D.demand i r
  demand_nonneg i r := mul_nonneg (hΩ r).le (D.demand_nonneg i r)
  demand_ne_zero i h := D.demand_ne_zero i <| funext fun r => by
    have := congrFun h r
    simp only [Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left (hΩ r).ne'

-- The demands of the agents of `κ`, for a map `f` from `κ` to the agents.
def comap {κ : Type*} (f : κ → ι) : TaskDemands κ ρ where
  demand k := D.demand (f k)
  demand_nonneg k := D.demand_nonneg (f k)
  demand_ne_zero k := D.demand_ne_zero (f k)

-- Some fraction in agent `i`'s demand vector is positive.
private theorem exists_demand_pos (i : ι) : ∃ r, 0 < D.demand i r := by
  obtain ⟨r, hr⟩ := Function.ne_iff.mp (D.demand_ne_zero i)
  exact ⟨r, lt_of_le_of_ne (D.demand_nonneg i r) (Ne.symm hr)⟩

-- Normalized demands are nonnegative.
theorem normalized_nonneg (i : ι) (r : ρ) : 0 ≤ D.normalized i r :=
  div_nonneg (D.demand_nonneg i r) (Real.iSup_nonneg fun r => D.demand_nonneg i r)

variable [Finite ρ]

-- Every fraction is at most the largest one.
private theorem demand_le_maxDemand (i : ι) (r : ρ) : D.demand i r ≤ D.maxDemand i :=
  le_ciSup (Set.finite_range _).bddAbove r

-- The largest fraction is positive.
theorem maxDemand_pos (i : ι) : 0 < D.maxDemand i := by
  obtain ⟨r, hr⟩ := D.exists_demand_pos i
  exact hr.trans_le (D.demand_le_maxDemand i r)

-- The largest fraction is attained.
private theorem exists_demand_eq_maxDemand (i : ι) : ∃ r, D.demand i r = D.maxDemand i := by
  obtain ⟨r, -⟩ := D.exists_demand_pos i
  have : Nonempty ρ := ⟨r⟩
  exact exists_eq_ciSup_of_finite

-- If `r₀` is a dominant resource of agent `i`, the largest fraction is `D i r₀`.
theorem maxDemand_eq_of_isDominant {i : ι} {r₀ : ρ} (h : D.IsDominant i r₀) :
    D.maxDemand i = D.demand i r₀ := by
  have : Nonempty ρ := ⟨r₀⟩
  exact le_antisymm (ciSup_le h) (D.demand_le_maxDemand i r₀)

-- If `r₀` is a dominant resource of agent `i`, its normalized demands are `D i r / D i r₀`.
theorem normalized_eq_of_isDominant {i : ι} {r₀ : ρ} (h : D.IsDominant i r₀) (r : ρ) :
    D.normalized i r = D.demand i r / D.demand i r₀ := by
  rw [normalized, D.maxDemand_eq_of_isDominant h]

/-- **Normalized demands lie in the unit interval.** For task demands $D$ of the Leontief model
with normalized demands $d_{ir} = D_{ir} / \max_{r'} D_{ir'}$:
1. $0 \le d_{ir} \le 1$ for every agent $i$ and resource $r$;
2. $d_{ir} = 1$ exactly when $r$ is a dominant resource of $i$, one of which a task of $i$ needs
   the largest fraction;
3. every agent has a dominant resource.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 2.1 (normalization by the largest fraction, so that $d_{ir} = 1$ on
the dominant resource) and Section 2.2 ($0 \le d_{ir} \le 1$) (the authors' copy of the journal
version, the version read); derived here: that $d_{ir} = 1$ only on dominant resources, and
item 3. -/
theorem normalized_spec (i : ι) :
    (∀ r, 0 ≤ D.normalized i r ∧ D.normalized i r ≤ 1) ∧
      (∀ r, D.normalized i r = 1 ↔ D.IsDominant i r) ∧ ∃ r, D.IsDominant i r := by
  have hM := D.maxDemand_pos i
  refine ⟨fun r => ⟨div_nonneg (D.demand_nonneg i r) hM.le,
    (div_le_one hM).2 (D.demand_le_maxDemand i r)⟩, fun r => ?_, ?_⟩
  · rw [normalized, div_eq_one_iff_eq hM.ne']
    constructor
    · intro h r'
      rw [h]
      exact D.demand_le_maxDemand i r'
    · intro h
      obtain ⟨r₁, hr₁⟩ := D.exists_demand_eq_maxDemand i
      exact le_antisymm (D.demand_le_maxDemand i r) (hr₁ ▸ h r₁)
  · obtain ⟨r, hr⟩ := D.exists_demand_eq_maxDemand i
    exact ⟨r, fun r' => hr ▸ D.demand_le_maxDemand i r'⟩

-- Some normalized demand of agent `i` is positive.
private theorem exists_normalized_pos (i : ι) : ∃ r, 0 < D.normalized i r := by
  obtain ⟨r, hr⟩ := (D.normalized_spec i).2.2
  exact ⟨r, by rw [((D.normalized_spec i).2.1 r).2 hr]; exact one_pos⟩

/-- **Leontief utilities are maxima, and dominant shares are utilities.** For task demands $D$ of
the Leontief model with normalized demands $d$, and an agent $i$:
1. for a bundle $a$ with $a_r \ge 0$ for every resource $r$, the utility $u_i(a)$ is the largest
   $y \ge 0$ with $a_r \ge y\,d_{ir}$ for every $r$;
2. for every $y \ge 0$, the bundle $y\,d_i$, holding the fraction $y\,d_{ir}$ of each resource
   $r$ (the bundle of an agent with dominant share $y$ in a non-wasteful allocation), has utility
   $u_i(y\,d_i) = y$.

Source: derived here, for the utility and the non-wasteful allocations of Parkes, Procaccia and
Shah, ACM Transactions on Economics and Computation 3(1), Article 3 (2015), Section 2.2 (the
authors' copy of the journal version, the version read). -/
theorem utility_spec (i : ι) :
    (∀ a : ρ → ℝ, (∀ r, 0 ≤ a r) →
        IsGreatest {y : ℝ | 0 ≤ y ∧ ∀ r, y * D.normalized i r ≤ a r} (D.utility i a)) ∧
      ∀ y : ℝ, 0 ≤ y → D.utility i (fun r => y * D.normalized i r) = y := by
  obtain ⟨r₀, hr₀⟩ := D.exists_normalized_pos i
  exact ⟨fun a ha => isGreatest_leontiefLevel hr₀ ha,
    fun y hy => leontiefLevel_smul hr₀ hy⟩

/-- **Number of tasks and utility.** For task demands $D$ of the Leontief model, given as
fractions of totals $\Omega_r > 0$ of the resources, let $\delta_{ir} = \Omega_r D_{ir}$ be the
absolute amount of resource $r$ one task of agent $i$ needs. For every bundle $A$, holding the
fraction $A_r$ of each resource $r$, the number of tasks agent $i$ can run with the absolute
amounts $\Omega_r A_r$ is $t_i(\Omega \cdot A) = u_i(A) / \max_r D_{ir}$, where $u$ is the
Leontief utility, and $\max_r D_{ir} > 0$; so for fixed totals the number of tasks and the
utility differ by a positive factor.

Source: derived here, for the model of Parkes, Procaccia and Shah, ACM Transactions on Economics
and Computation 3(1), Article 3 (2015), Sections 2.1 and 2.2 (the authors' copy of the journal
version, the version read), and the tasks of Ghodsi, Zaharia, Hindman, Konwinski, Shenker and
Stoica, NSDI 2011, Section 4.1. -/
theorem taskCount_eq_utility_div (Ω : ρ → ℝ) (hΩ : ∀ r, 0 < Ω r) (i : ι) (A : ρ → ℝ) :
    (D.toAbsolute Ω hΩ).taskCount i (fun r => Ω r * A r) = D.utility i A / D.maxDemand i ∧
      0 < D.maxDemand i := by
  have hM := D.maxDemand_pos i
  refine ⟨?_, hM⟩
  have hset : {y : ℝ | 0 ≤ y ∧ ∀ r, y * (Ω r * D.demand i r) ≤ Ω r * A r} =
      (D.maxDemand i)⁻¹ • {y : ℝ | 0 ≤ y ∧ ∀ r, y * D.normalized i r ≤ A r} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨hy, h⟩
      refine ⟨y * D.maxDemand i, ⟨mul_nonneg hy hM.le, fun r => ?_⟩, ?_⟩
      · have h1 : Ω r * (y * D.demand i r) ≤ Ω r * A r := by linarith [h r]
        have h2 := le_of_mul_le_mul_left h1 (hΩ r)
        rw [normalized]
        calc y * D.maxDemand i * (D.demand i r / D.maxDemand i) = y * D.demand i r := by
              field_simp
          _ ≤ A r := h2
      · field_simp
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      refine ⟨mul_nonneg (inv_nonneg.2 hM.le) hz, fun r => ?_⟩
      have h1 := h r
      rw [normalized] at h1
      have h2 : (D.maxDemand i)⁻¹ * z * D.demand i r ≤ A r := by
        calc (D.maxDemand i)⁻¹ * z * D.demand i r = z * (D.demand i r / D.maxDemand i) := by
              field_simp
          _ ≤ A r := h1
      calc (D.maxDemand i)⁻¹ * z * (Ω r * D.demand i r)
          = Ω r * ((D.maxDemand i)⁻¹ * z * D.demand i r) := by ring
        _ ≤ Ω r * A r := mul_le_mul_of_nonneg_left h2 (hΩ r).le
  simp only [taskCount, utility, leontiefLevel, toAbsolute]
  rw [hset, Real.sSup_smul_of_nonneg (inv_nonneg.2 hM.le), smul_eq_mul, div_eq_inv_mul]

end TaskDemands

/-! ### Allocations and mechanisms -/

/-- **Allocation of divisible resources.** An allocation gives agent `i` the fraction
`A i r ≥ 0` of resource `r`, with `∑ i, A i r ≤ 1` for every resource `r`.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 2.2 (the authors' copy of the journal version, the version read). -/
structure ResourceAllocation (ι ρ : Type*) [Fintype ι] where
  /-- The fraction of resource `r` agent `i` receives. -/
  share : ι → ρ → ℝ
  /-- Every fraction is nonnegative. -/
  share_nonneg : ∀ i r, 0 ≤ share i r
  /-- The fractions of each resource sum to at most `1`. -/
  sum_share_le_one : ∀ r, ∑ i, share i r ≤ 1

/-- **Non-wasteful allocation.** For task demands `D` with normalized demands `d`, an allocation
`A` is non-wasteful when every agent `i` receives a bundle proportional to its normalized
demands: `A i r = y i * d i r` for every resource `r`, for some `y i ≥ 0`, agent `i`'s dominant
share.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 2.2 (the authors' copy of the journal version, the version read). -/
def ResourceAllocation.IsNonWasteful [Fintype ι] (D : TaskDemands ι ρ)
    (A : ResourceAllocation ι ρ) : Prop :=
  ∀ i, ∃ y : ℝ, 0 ≤ y ∧ ∀ r, A.share i r = y * D.normalized i r

/-- **Multi-resource allocation mechanism.** A mechanism maps reported task demands `D` to an
allocation of the resources to the agents.

Source: introduced here, for the resource allocation mechanisms of Parkes, Procaccia and Shah,
ACM Transactions on Economics and Computation 3(1), Article 3 (2015), Section 2.2 (the authors'
copy of the journal version, the version read), which are stated there as maps from normalized
demand vectors to allocations. -/
def AllocationMechanism (ι ρ : Type*) [Fintype ι] : Type _ :=
  TaskDemands ι ρ → ResourceAllocation ι ρ

namespace AllocationMechanism

variable [Fintype ι] (M : AllocationMechanism ι ρ)

/-- **Sharing incentive.** A mechanism satisfies sharing incentive when, for all reported task
demands `D` and every agent `i`, the agent values the bundle it receives at least as much as the
equal split `(1/n, …, 1/n)` of every resource, where `n` is the number of agents:
`u i (1/n, …, 1/n) ≤ u i (A i)` for the allocation `A` the mechanism returns, with `u` the
Leontief utilities of `D`.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 2.3 (the authors' copy of the journal version, the version read);
Ghodsi, Zaharia, Hindman, Konwinski, Shenker and Stoica, NSDI 2011, Section 3. -/
def SharingIncentive : Prop :=
  ∀ (D : TaskDemands ι ρ) (i : ι),
    D.utility i (fun _ => 1 / (Fintype.card ι : ℝ)) ≤ D.utility i ((M D).share i)

/-- **Envy-freeness.** A mechanism is envy-free when, for all reported task demands `D` and all
agents `i` and `j`, agent `i` values its own bundle at least as much as agent `j`'s:
`u i (A j) ≤ u i (A i)` for the allocation `A` the mechanism returns, with `u` the Leontief
utilities of `D`.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 2.3 (the authors' copy of the journal version, the version read);
Ghodsi, Zaharia, Hindman, Konwinski, Shenker and Stoica, NSDI 2011, Section 3. -/
def EnvyFree : Prop :=
  ∀ (D : TaskDemands ι ρ) (i j : ι), D.utility i ((M D).share j) ≤ D.utility i ((M D).share i)

/-- **Pareto optimality.** A mechanism is Pareto optimal when, for all reported task demands
`D`, no allocation `B` makes some agent strictly better off than the allocation `A` the
mechanism returns without making another agent worse off: if `u i (A i) < u i (B i)` for some
agent `i`, then `u j (B j) < u j (A j)` for some agent `j`, with `u` the Leontief utilities of
`D`.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 2.3 (the authors' copy of the journal version, the version read);
Ghodsi, Zaharia, Hindman, Konwinski, Shenker and Stoica, NSDI 2011, Section 3. -/
def ParetoOptimal : Prop :=
  ∀ (D : TaskDemands ι ρ) (B : ResourceAllocation ι ρ),
    (∃ i, D.utility i ((M D).share i) < D.utility i (B.share i)) →
      ∃ j, D.utility j (B.share j) < D.utility j ((M D).share j)

/-- **Strategyproofness.** A mechanism is strategyproof when no agent strictly gains, by its true
utility, from reporting a false demand vector, whatever the others report: for all task demands
`D`, in which agent `i`'s demand vector is its true one, and all reports `D'` that agree with `D`
except possibly for agent `i`, `u i (A' i) ≤ u i (A i)`, where `A` and `A'` are the allocations
the mechanism returns for `D` and `D'` and `u` are the Leontief utilities of `D`.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 2.3 (the authors' copy of the journal version, the version read);
Ghodsi, Zaharia, Hindman, Konwinski, Shenker and Stoica, NSDI 2011, Section 3. -/
def Strategyproof : Prop :=
  ∀ (D D' : TaskDemands ι ρ) (i : ι), (∀ j, j ≠ i → D'.demand j = D.demand j) →
    D.utility i ((M D').share i) ≤ D.utility i ((M D).share i)

/-- **Group strategyproofness.** A mechanism is group strategyproof when, in every coalition
that misreports, some member does not strictly gain: for all task demands `D`, every nonempty
set `C` of agents and all reports `D'` that agree with `D` outside `C`, some agent `i ∈ C` has
`u i (A' i) ≤ u i (A i)`, where `A` and `A'` are the allocations the mechanism returns for `D`
and `D'` and `u` are the Leontief utilities of `D`.

Source: Parkes, Procaccia and Shah, ACM Transactions on Economics and Computation 3(1),
Article 3 (2015), Section 3 (the authors' copy of the journal version, the version read). -/
def GroupStrategyproof : Prop :=
  ∀ (D D' : TaskDemands ι ρ) (C : Finset ι), C.Nonempty → (∀ j ∉ C, D'.demand j = D.demand j) →
    ∃ i ∈ C, D.utility i ((M D').share i) ≤ D.utility i ((M D).share i)

/-- **Resource monotonicity.** A mechanism is resource monotone when adding resources reduces no
agent's number of tasks: for all absolute task demands `δ`, where one task of agent `i` needs the
amount `δ i r` of resource `r`, and all totals `Ω` and `Ω'` with `0 < Ω r ≤ Ω' r` for every
resource `r`, every agent `i` has `t i (Ω • A i) ≤ t i (Ω' • A' i)`. Here the mechanism is applied
to the fractions `δ i r / Ω r` and `δ i r / Ω' r`, returning the allocations `A` and `A'`; agent
`i` then holds the absolute amounts `Ω r * A i r` and `Ω' r * A' i r`, and `t i` is its number
of tasks for the absolute task demands `δ`.

Source: introduced here, for resource monotonicity, "if more resources are added to the system,
none of the allocations of the existing users should decrease", of Ghodsi, Zaharia, Hindman,
Konwinski, Shenker and Stoica, NSDI 2011, Section 3, which is stated there in words. -/
def ResourceMonotone : Prop :=
  ∀ (δ : TaskDemands ι ρ) (Ω Ω' : ρ → ℝ) (hΩ : ∀ r, 0 < Ω r) (hΩ' : ∀ r, 0 < Ω' r),
    (∀ r, Ω r ≤ Ω' r) → ∀ i,
      δ.taskCount i (fun r => Ω r * (M (δ.ofAbsolute Ω hΩ)).share i r) ≤
        δ.taskCount i (fun r => Ω' r * (M (δ.ofAbsolute Ω' hΩ')).share i r)

end AllocationMechanism

/-- **Population monotonicity.** A family of mechanisms, one for each finite set `s` of agents,
is population monotone when, with the totals unchanged, an agent's leaving decreases no other
agent's utility: for every finite set `s` of agents, all task demands `D` of the agents of `s`,
every agent `i ∈ s` and every other agent `j ∈ s`, the utility of `j` in the allocation for `s`
is at most its utility in the allocation for `s` without `i`, computed for the demands `D` of
the agents that remain.

Source: introduced here, for population monotonicity, "when a user leaves the system and
relinquishes her resources, none of the allocations of the remaining users should decrease", of
Ghodsi, Zaharia, Hindman, Konwinski, Shenker and Stoica, NSDI 2011, Section 3, which is stated
there in words. -/
def PopulationMonotone [DecidableEq ι] (M : ∀ s : Finset ι, AllocationMechanism s ρ) : Prop :=
  ∀ (s : Finset ι) (D : TaskDemands s ρ) (i j : ι), i ∈ s → ∀ hj : j ∈ s.erase i,
    D.utility ⟨j, mem_of_mem_erase hj⟩ ((M s D).share ⟨j, mem_of_mem_erase hj⟩) ≤
      (D.comap fun k : s.erase i => (⟨k, mem_of_mem_erase k.2⟩ : s)).utility ⟨j, hj⟩
        ((M (s.erase i) (D.comap fun k : s.erase i => (⟨k, mem_of_mem_erase k.2⟩ : s))).share
          ⟨j, hj⟩)

end MathlibExt.GameTheory.FairDivision.Leontief
