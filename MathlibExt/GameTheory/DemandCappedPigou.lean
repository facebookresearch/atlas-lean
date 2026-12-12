/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PigouPriceOfAnarchy

@[expose] public section

namespace MathlibExt.GameTheory

open Finset
open scoped ENNReal NNReal

namespace Pigou

/-- **Pigou bound up to a fixed demand.** For a class of latency functions $C$ and a demand
cap $R$, take the supremum of the two-link Pigou ratios for $c\in C$, loads $0\le r\le R$,
and splits $0\le x\le r$. The zero-cost convention is that comparing two zero costs gives
ratio one.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §8.1.4, (8.8) and Theorem 8.1.15, p. 155. The book
minimizes split cost at fixed load and takes the demand-capped bound over latencies and loads.
The nested extended-real suprema over individual splits and the value one for two zero costs are
the conventions here. -/
noncomputable def demandBound (C : Set Latency) (R : ℝ≥0) : ℝ≥0∞ :=
  ⨆ (c : C) (r : Set.Iic R) (x : Set.Iic r.val), ratio c.val r.val x.val

private theorem ratio_le_demandBound {C : Set Latency} {R : ℝ≥0} (c : C) {r : ℝ≥0}
    (hr : r ≤ R) (x : ℝ≥0) : ratio c.val r x ≤ demandBound C R := by
  have h (y : Set.Iic r) : ratio c.val r y.val ≤ demandBound C R := by
    exact le_iSup_of_le c (le_iSup_of_le (⟨r, hr⟩ : Set.Iic R)
      (le_iSup (fun z : Set.Iic r => ratio c.val r z.val) y))
  by_cases hx : x ≤ r
  · exact h ⟨x, hx⟩
  · have hself := h ⟨r, le_rfl⟩
    exact (ratio_le_one_of_le c.val (le_of_not_ge hx)).trans (by simpa [ratio_self] using hself)

private theorem edge_bound {C : Set Latency} {R : ℝ≥0} (c : C) (r x : ℝ≥0) (hr : r ≤ R)
    {a : ℝ} (ha : 0 ≤ a) (h : demandBound C R = ENNReal.ofReal a) :
    equilibriumCost c.val r ≤ a * splitCost c.val r x := by
  by_cases hz : splitCost c.val r x = 0
  · rw [hz, mul_zero, equilibriumCost_eq_zero_of_splitCost_eq_zero c.val hz]
  · have hs := lt_of_le_of_ne (splitCost_nonneg c.val r x) (Ne.symm hz)
    have hratio := ratio_le_demandBound c hr x
    rwa [ratio, ite_eq_right hz, h, ENNReal.ofReal_le_ofReal_iff ha, div_le_iff₀ hs] at hratio

end Pigou

namespace SelfishRouting.RoutingInstance

open Pigou

/-- **Demand-capped price of anarchy.** In a nonatomic routing instance with finitely many edges,
paths and commodities, for nonnegative continuous nondecreasing latencies in $C$, a Wardrop flow
costs at most the Pigou bound up to the network's total demand times the cost of any feasible flow
for the same demand. Only two-link comparisons at demands no larger than the traffic actually routed
contribute to the factor.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §8.1.4, Theorem 8.1.15, pp. 155–156, for one
source–sink demand and an optimal comparison; the multicommodity inequality against any feasible
flow, including zero-cost comparisons, is proved here. -/
theorem IsWardrop.cost_le_demandBound_mul {E ι P : Type*} [Fintype E] [Fintype ι] [Fintype P]
    [DecidableEq E] [DecidableEq ι] {N : RoutingInstance E ι P} {C : Set Latency}
    (hC : ∀ e, ∃ c ∈ C, ∀ x : ℝ≥0, N.latency e x = c x) {r : ι → ℝ} {f g : P → ℝ}
    (hw : N.IsWardrop f) (hf : N.IsFeasible r f) (hg : N.IsFeasible r g) :
    ENNReal.ofReal (N.cost f) ≤ demandBound C (∑ i, r i).toNNReal * ENNReal.ofReal (N.cost g) := by
  classical
  let R := (∑ i, r i).toNNReal
  by_cases hz : ENNReal.ofReal (N.cost g) = 0
  · have h := hw.ofReal_cost_le_bound_mul hC hf hg
    simpa only [hz, mul_zero] using h
  by_cases hinf : demandBound C R = ⊤
  · change _ ≤ demandBound C R * _; rw [hinf, ENNReal.top_mul hz]; exact le_top
  let a := (demandBound C R).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have heq : demandBound C R = ENNReal.ofReal a := (ENNReal.ofReal_toReal hinf).symm
  choose c hc hl using hC
  have htotal : ∑ p, f p = ∑ i, r i := by
    rw [← sum_fiberwise univ N.commodity f]; exact sum_congr rfl fun i _ => hf.2 i
  have hedge (e : E) : N.latency e (N.edgeFlow f e) * N.edgeFlow f e ≤
      a * (N.latency e (N.edgeFlow g e) * N.edgeFlow g e +
        (N.edgeFlow f e - N.edgeFlow g e) * N.latency e (N.edgeFlow f e)) := by
    let u : ℝ≥0 := ⟨_, N.edgeFlow_nonneg hf.1 e⟩
    let v : ℝ≥0 := ⟨_, N.edgeFlow_nonneg hg.1 e⟩
    have hcap : (u : ℝ) ≤ ∑ i, r i := htotal ▸
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ => hf.1 p)
    have hr : u ≤ R := by
      change (u : ℝ) ≤ ((∑ i, r i).toNNReal : ℝ)
      exact hcap.trans (Real.le_coe_toNNReal _)
    have h := Pigou.edge_bound (⟨c e, hc e⟩ : C) u v hr ha heq
    have h1 := hl e u; have h2 := hl e v
    dsimp [equilibriumCost, splitCost, u, v] at h h1 h2; rw [← h1, ← h2] at h
    change N.edgeFlow f e * N.latency e (N.edgeFlow f e) ≤
      a * (N.edgeFlow g e * N.latency e (N.edgeFlow g e) +
        (N.edgeFlow f e - N.edgeFlow g e) * N.latency e (N.edgeFlow f e)) at h
    simpa only [mul_comm (N.edgeFlow f e) (N.latency e (N.edgeFlow f e)),
      mul_comm (N.edgeFlow g e) (N.latency e (N.edgeFlow g e))] using h
  have hsum := sum_le_sum fun e (_ : e ∈ univ) => hedge e
  rw [← mul_sum] at hsum
  have hexpand : ∑ e, (N.latency e (N.edgeFlow g e) * N.edgeFlow g e +
      (N.edgeFlow f e - N.edgeFlow g e) * N.latency e (N.edgeFlow f e)) =
      N.cost g + N.cost f - ∑ e, N.latency e (N.edgeFlow f e) * N.edgeFlow g e := by
    simp only [cost, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have hvi := hw.cost_le_sum_latency_mul_edgeFlow hf hg
  rw [hexpand] at hsum
  change _ ≤ demandBound C R * _
  rw [heq, ← ENNReal.ofReal_mul ha]; apply ENNReal.ofReal_le_ofReal
  exact hsum.trans (mul_le_mul_of_nonneg_left (by linarith) ha)

end SelfishRouting.RoutingInstance
end MathlibExt.GameTheory
