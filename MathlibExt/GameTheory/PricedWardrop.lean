/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfishRouting
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Option

@[expose] public section

/-! # Priced Wardrop equilibrium with reservation utility

For finitely many parallel links with real-valued latencies continuous and nondecreasing on
`[0, ∞)` and nonnegative prices, the reservation utility `R` becomes one extra path of
constant cost `R`. It carries the part of the potential demand `d` not sent on the real links.
The resulting one-commodity flow must be feasible and satisfy the usual Wardrop condition.

`isPricedWardrop_iff` gives the inequalities of Acemoglu and Ozdaglar, Lemma 2.1, in the
uncapacitated setting, without requiring convexity or zero latency at zero flow. A tie with
`R` allows unmet demand; with no real links, all nonnegative demand takes the outside option.
Social surplus counts only the transmitted flow, provider profit is total payments, and
consumer surplus is the difference.

## References

* Daron Acemoglu and Asuman Ozdaglar, "Competition and Efficiency in Congested Markets",
  Mathematics of Operations Research 32(1) (2007), 1–31, Definition 2.1 and Lemma 2.1
  (pp. 4–5), equation (8) and §3 (pp. 7–8). https://doi.org/10.1287/moor.1060.0231
-/

namespace MathlibExt.GameTheory.SelfishRouting

open Finset

variable {ι : Type*}

-- Each path consists of its own edge; `none` is the outside option.
noncomputable def routingWithOutside (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (R : ℝ) :
    RoutingInstance (Option ι) Unit (Option ι) where
  commodity _ := ()
  edges j := {j}
  latency j t := j.elim R (fun i => ℓ i t + p i)

variable [Fintype ι]

-- The link flows `x`, with the unused demand `d - ∑ i, x i` on the outside option.
noncomputable def flowWithOutside (d : ℝ) (x : ι → ℝ) : Option ι → ℝ :=
  fun j => j.elim (d - ∑ i, x i) x

/-- **Priced Wardrop equilibrium with reservation utility.** On a finite set of parallel links,
require real-valued latencies `ℓ i` continuous and nondecreasing on `[0, ∞)` and prices `p i ≥ 0`.
Each real link `i` is a one-edge path with cost `ℓ i (x i) + p i` at flow `x i`. An extra
one-edge path of constant cost `R` carries the unused demand `d - ∑ i, x i`. The augmented flow
must be feasible for demand `d` and Wardrop on these paths of one commodity. Thus ties with `R`
permit unused demand, and if there are no real links the only condition is `0 ≤ d`.
See Acemoglu and Ozdaglar (2007), Definition 2.1 and Lemma 2.1, for the real-valued case. -/
def IsPricedWardrop (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (d R : ℝ) (x : ι → ℝ) : Prop := by
  classical
  exact (∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) ∧ (∀ i, MonotoneOn (ℓ i) (Set.Ici 0)) ∧
    (∀ i, 0 ≤ p i) ∧
    (routingWithOutside ℓ p R).IsFeasible (fun _ => d) (flowWithOutside d x) ∧
    (routingWithOutside ℓ p R).IsWardrop (flowWithOutside d x)

-- The augmented flow is feasible exactly when the link flows are nonnegative and use at most `d`.
theorem feasible_withOutside_iff (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (d R : ℝ) (x : ι → ℝ) :
    (routingWithOutside ℓ p R).IsFeasible (fun _ => d) (flowWithOutside d x) ↔
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ d := by
  constructor
  · intro h
    exact ⟨fun i => h.1 (some i), sub_nonneg.mp (h.1 none)⟩
  · rintro ⟨hx, hd⟩
    refine ⟨?_, fun u => ?_⟩
    · intro j
      cases j with
      | none => exact sub_nonneg.mpr hd
      | some i => exact hx i
    · cases u
      simp [routingWithOutside, flowWithOutside, univ_option]

open scoped Classical in
-- Each path of the augmented instance is its own edge, so an edge's flow is its path's flow.
theorem edgeFlow_withOutside (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (R : ℝ) (f : Option ι → ℝ)
    (j : Option ι) : (routingWithOutside ℓ p R).edgeFlow f j = f j := by
  simp [RoutingInstance.edgeFlow, routingWithOutside, Finset.sum_filter]

open scoped Classical in
private theorem pathLatency_withOutside (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (R : ℝ)
    (f : Option ι → ℝ) (j : Option ι) :
    (routingWithOutside ℓ p R).pathLatency f j = j.elim R (fun i => ℓ i (f (some i)) + p i) := by
  classical
  have hedge : (routingWithOutside ℓ p R).edgeFlow f j = f j := edgeFlow_withOutside ℓ p R f j
  unfold RoutingInstance.pathLatency
  change ∑ e ∈ ({j} : Finset (Option ι)),
    (routingWithOutside ℓ p R).latency e ((routingWithOutside ℓ p R).edgeFlow f e) = _
  rw [Finset.sum_singleton, hedge]
  cases j <;> rfl

/-- **Link inequalities for priced Wardrop equilibrium.** For finitely many real links, the
augmented equilibrium is equivalent to continuity and monotonicity on `[0, ∞)`, nonnegative
prices and flows, total flow at most `d`, and the following two cost conditions. Every used link
has effective cost `ℓ i (x i) + p i` no greater than that of any real link and no greater than
`R`. If any real link has effective cost strictly below `R`, total flow equals `d`. The two
cost conditions are vacuous on an empty set of real links. -/
theorem isPricedWardrop_iff {ℓ : ι → ℝ → ℝ} {p : ι → ℝ} {d R : ℝ} {x : ι → ℝ} :
    IsPricedWardrop ℓ p d R x ↔
      (∀ i, ContinuousOn (ℓ i) (Set.Ici 0)) ∧ (∀ i, MonotoneOn (ℓ i) (Set.Ici 0)) ∧
        (∀ i, 0 ≤ p i) ∧ (∀ i, 0 ≤ x i) ∧ (∑ i, x i) ≤ d ∧
        (∀ i, 0 < x i → (∀ j, ℓ i (x i) + p i ≤ ℓ j (x j) + p j) ∧ ℓ i (x i) + p i ≤ R) ∧
        ((∃ j, ℓ j (x j) + p j < R) → (∑ i, x i) = d) := by
  classical
  unfold IsPricedWardrop
  rw [feasible_withOutside_iff]
  constructor
  · rintro ⟨hc, hm, hp, ⟨hx, hd⟩, hw⟩
    refine ⟨hc, hm, hp, hx, hd, ?_, ?_⟩
    · intro i hi
      constructor
      · intro j
        simpa [pathLatency_withOutside, flowWithOutside] using hw (some i) (some j) rfl hi
      · simpa [pathLatency_withOutside, flowWithOutside] using hw (some i) none rfl hi
    · rintro ⟨j, hj⟩
      refine le_antisymm hd (le_of_not_gt fun hlt => (not_le_of_gt hj) ?_)
      simpa [pathLatency_withOutside, flowWithOutside] using hw none (some j) rfl (sub_pos.mpr hlt)
  · rintro ⟨hc, hm, hp, hx, hd, hused, hfull⟩
    refine ⟨hc, hm, hp, ⟨hx, hd⟩, ?_⟩
    intro i j _ hi
    rw [pathLatency_withOutside, pathLatency_withOutside]
    cases i with
    | none =>
      cases j with
      | none => exact le_rfl
      | some j =>
        change R ≤ ℓ j (x j) + p j
        exact le_of_not_gt fun hj => (ne_of_lt (sub_pos.mp hi)) (hfull ⟨j, hj⟩)
    | some i =>
      cases j with
      | none => exact (hused i hi).2
      | some j => exact (hused i hi).1 j

/-- **Social surplus of a parallel-link flow.** Sum `x i * (R - ℓ i (x i))` over the finite
set of links: the value of transmitted flow minus its total latency, without subtracting
payments. This formula is defined for any real flow vector and is zero on an empty set of links.
See Acemoglu and Ozdaglar (2007), equation (8), p. 7. -/
noncomputable def pricedSocialSurplus (ℓ : ι → ℝ → ℝ) (R : ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, x i * (R - ℓ i (x i))

/-- **Provider profit of a parallel-link flow.** Sum the payments `p i * x i` on the finite
set of links, with no operating costs deducted. The formula is defined for any real prices
and flows and is zero on an empty set of links. See Acemoglu and Ozdaglar (2007), §3, p. 7. -/
noncomputable def pricedProviderProfit (p x : ι → ℝ) : ℝ :=
  ∑ i, x i * p i

/-- **Consumer surplus of a parallel-link flow.** Social surplus minus provider profit, i.e.
transmitted value less both latency and payments on the finite set of links. This formula is
defined for any real prices and flows and is zero on an empty set of links.
See Acemoglu and Ozdaglar (2007), §3, p. 8. -/
noncomputable def pricedConsumerSurplus (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (R : ℝ) (x : ι → ℝ) : ℝ :=
  pricedSocialSurplus ℓ R x - pricedProviderProfit p x

/-- **Aggregate social surplus formula.** For any real flow on finitely many links, social
surplus is `R` times the total transmitted flow minus total latency. -/
theorem pricedSocialSurplus_eq (ℓ : ι → ℝ → ℝ) (R : ℝ) (x : ι → ℝ) :
    pricedSocialSurplus ℓ R x = R * (∑ i, x i) - ∑ i, x i * ℓ i (x i) := by
  simp only [pricedSocialSurplus, mul_sub, sum_sub_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- **Total payments formula.** For any real prices and flows on finitely many links,
provider profit is the sum of the price times the transmitted flow on each link. -/
theorem pricedProviderProfit_eq (p x : ι → ℝ) : pricedProviderProfit p x = ∑ i, p i * x i := by
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- **Per-link consumer surplus formula.** For any real prices and flows on finitely many
links, weight the difference between `R` and each link's effective cost by the flow on
that link, then sum. -/
theorem pricedConsumerSurplus_eq_sum (ℓ : ι → ℝ → ℝ) (p : ι → ℝ) (R : ℝ) (x : ι → ℝ) :
    pricedConsumerSurplus ℓ p R x = ∑ i, x i * (R - (ℓ i (x i) + p i)) := by
  rw [pricedConsumerSurplus, pricedSocialSurplus, pricedProviderProfit, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end MathlibExt.GameTheory.SelfishRouting
