/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Entry thresholds on parallel roads with affine delays -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ParallelRouteEntryDemand

open Finset

/-- **Demand at a prescribed common delay.** Route $i$ has free delay $b_i$ and positive
inverse slope $k_i$; at load $x_i$ its delay is $b_i+x_i/k_i$. At common delay $L$ put
$k_i\max(0,L-b_i)$ on each road. Their sum is the total demand served at this delay. A road
at its free delay has not yet received positive traffic.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.1.3, p. 152, compares used paths with
all alternative paths. This demand parameterization specializes that condition to affine links. -/
def demand {I : Type*} [Fintype I] (k b : I → ℝ) (L : ℝ) := ∑ i, k i * max 0 (L - b i)

/-- **Entry occurs strictly above the route's opening demand.** An affine parallel-link flow
at common delay $L$ has nonnegative loads, all route delays at least $L$, and equality on
every positive-load route. These conditions give exactly the positive-part formula for each
load. In particular route $i$ carries traffic exactly when total demand exceeds the demand
served at $b_i$. Two routes with equal intercepts therefore open at the same demand, and
neither has positive traffic at that demand. This also covers zero total flow.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.1.3, p. 152, specifies the equilibrium
condition. Its inversion and the explicit demand threshold of each link are derived here. -/
theorem entry {I : Type*} [Fintype I] (k b x : I → ℝ) (hk : ∀ i, 0 < k i) (L : ℝ) :
    let eqm := ∀ i, 0 ≤ x i ∧ L ≤ b i + x i / k i ∧ (0 < x i → b i + x i / k i=L)
    (eqm ↔ ∀ i, x i=k i * max 0 (L - b i)) ∧
      (eqm → ∀ i, 0 < x i ↔ demand k b (b i) < ∑ j, x j) := by
  intro eqm
  have formula : eqm ↔ ∀ i, x i=k i * max 0 (L - b i) := by
    constructor
    · intro h i; obtain ⟨nn, lower, used⟩ := h i
      rcases nn.eq_or_lt with z|p
      · rw [← z, zero_div, add_zero] at lower
        rw [← z, max_eq_left (sub_nonpos.mpr lower), mul_zero]
      · have e : x i / k i=L - b i := by linarith [used p]
        have hL : 0 ≤ L - b i := e ▸ div_nonneg nn (hk i).le
        rw [max_eq_right hL, mul_comm]; exact (div_eq_iff (hk i).ne').1 e
    · intro h i; rw [h i]; rcases le_total L (b i) with l|l
      · rw [max_eq_left (sub_nonpos.mpr l), mul_zero, zero_div, add_zero]; simp [l]
      · rw [max_eq_right (sub_nonneg.mpr l), mul_div_cancel_left₀ _ (hk i).ne']
        exact ⟨mul_nonneg (hk i).le (sub_nonneg.mpr l), by linarith, fun _ => by ring⟩
  refine ⟨formula, ?_⟩; intro h i; have f := formula.1 h
  have mass : (∑ j, x j) = demand k b L := sum_congr rfl (fun j _ => f j)
  rw [mass, f i]; constructor
  · intro pos; have lt : b i < L := by
      by_contra! no; rw [max_eq_left (sub_nonpos.mpr no), mul_zero] at pos; linarith
    apply sum_lt_sum
    · intro j _; exact mul_le_mul_of_nonneg_left (max_le_max_left _ (by linarith)) (hk j).le
    · refine ⟨i, mem_univ _, ?_⟩
      rw [sub_self, max_self, mul_zero, max_eq_right (sub_nonneg.mpr lt.le)]
      exact mul_pos (hk i) (sub_pos.mpr lt)
  · intro gt; have lt : b i < L := by
      by_contra! no; apply (not_lt_of_ge ?_) gt; apply sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left (max_le_max_left _ (by linarith)) (hk j).le
    rw [max_eq_right (sub_nonneg.mpr lt.le)]; exact mul_pos (hk i) (sub_pos.mpr lt)

/-- **Exact slope between opening levels.** Suppose $L≤H$ and every route intercept lies
outside the open interval $(L,H)$. The additional demand served is $(H-L)$ times the sum of
inverse slopes of routes whose intercept is at most $L$. Thus the marginal increase in delay
per unit of demand on that segment is the reciprocal of this sum when it is positive.
An intercept equal to the upper endpoint contributes nothing during the interval.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 8.1.3, p. 152, gives Wardrop's used-path
criterion. This finite affine segment identity is proved here. -/
theorem segment {I : Type*} [Fintype I] (k b : I → ℝ) (L H : ℝ) (ord : L ≤ H)
    (clear : ∀ i, b i ≤ L ∨ H ≤ b i) : demand k b H - demand k b L =
      (H - L)*∑ i, if b i ≤ L then k i else 0 := by
  dsimp [demand]; rw [← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro i _
  by_cases low : b i ≤ L
  · rw [ite_eq_left low, max_eq_right (sub_nonneg.mpr (low.trans ord)),
      max_eq_right (sub_nonneg.mpr low)]
    ring
  · have high := (clear i).resolve_left low
    rw [ite_eq_right low, max_eq_left (sub_nonpos.mpr high),
      max_eq_left (sub_nonpos.mpr (ord.trans high))]; ring

end MathlibExt.GameTheory.ParallelRouteEntryDemand
