/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# Economic dispatch with quadratic costs and generator limits

## i. Overview

For a finite fleet at one bus, total production must equal demand. Each generator has
a closed output interval and a strictly convex quadratic cost. At a common price, project its
unconstrained response onto its own interval. Total output varies continuously between
the aggregate limits, so every demand in that range admits a clearing price.

The cost of any other feasible schedule exceeds the clearing schedule's cost by at
least a weighted sum of squared output changes. This proves uniqueness of the schedule
even when several prices clear demand. There are no line constraints or network losses.

## ii. Key results

* `exists_clearing_price_iff` characterizes the range of total supply.
* `cost_gap` bounds the cost of redistributing generation at fixed demand.
* `isMinOn_iff_eq_dispatch` identifies the optimum given any clearing price.
* `existsUnique_optimal_iff` characterizes demand admitting a unique optimal schedule.

## iii. References

* [M. Baranwal et al., *Robust Distributed Fixed-Time Economic Dispatch under
  Time-Varying Topology* (§II, equations (4) and (6))][baranwal2020dispatch].
-/

@[expose] public section

namespace PhyslibExt.Circuits.QuadraticDispatch

variable {ι : Type*}

/-- Project each generator's inverse marginal cost `(price - b i) / (2 * a i)` onto
its output interval. The formula is used with positive quadratic coefficients. The
projection also covers a unit with equal lower and upper limits.

Source: [M. Baranwal et al., *Robust Distributed Fixed-Time Economic Dispatch under
Time-Varying Topology* (§II.D–E, equations (4) and (6))][baranwal2020dispatch].
We take the algebraic response in (6) and impose (4) by projection. Nonnegativity of
the output follows when the lower limit is nonnegative. -/
noncomputable def dispatch (a b : ι → ℝ) {lo hi : ι → ℝ} (hlim : lo ≤ hi)
    (price : ℝ) (i : ι) : ℝ :=
  Set.projIcc (lo i) (hi i) (hlim i) ((price - b i) / (2 * a i))

variable [Fintype ι]

/-- Schedules within the generator limits whose total output equals demand `d`.

Source: [M. Baranwal et al., *Robust Distributed Fixed-Time Economic Dispatch under
Time-Varying Topology* (§II, equation (4))][baranwal2020dispatch]. -/
def feasible (lo hi : ι → ℝ) (d : ℝ) : Set (ι → ℝ) :=
  {p | (∀ i, p i ∈ Set.Icc (lo i) (hi i)) ∧ ∑ i, p i = d}

/-- Total generation cost at schedule `p`, with quadratic, linear and constant
coefficients `a`, `b` and `c`. We allow arbitrary real linear and constant terms.

Source: [M. Baranwal et al., *Robust Distributed Fixed-Time Economic Dispatch under
Time-Varying Topology* (§II, equation (4))][baranwal2020dispatch]. -/
noncomputable def cost (a b c p : ι → ℝ) : ℝ :=
  ∑ i, (a i * p i ^ 2 + b i * p i + c i)

variable {a b lo hi : ι → ℝ} {d price : ℝ}

/-- With positive quadratic coefficients and ordered output limits, some price clears
demand exactly when demand lies between the sums of the lower and upper limits.
This includes both endpoints and is derived here by continuity of total supply. -/
lemma exists_clearing_price_iff (ha : ∀ i, 0 < a i) (b : ι → ℝ) (hlim : lo ≤ hi)
    (d : ℝ) :
    (∃ price, ∑ i, dispatch a b hlim price i = d) ↔
      (∑ i, lo i) ≤ d ∧ d ≤ ∑ i, hi i := by
  constructor
  · rintro ⟨price, rfl⟩
    have h (i : ι) : dispatch a b hlim price i ∈ Set.Icc (lo i) (hi i) :=
      (Set.projIcc _ _ (hlim i) _).property
    exact ⟨Finset.sum_le_sum fun i _ => (h i).1, Finset.sum_le_sum fun i _ => (h i).2⟩
  · intro hd
    let supply (t : ℝ) := ∑ i, dispatch a b hlim t i
    have hcont : Continuous supply := by
      apply continuous_finsetSum
      intro i _
      exact (continuous_projIcc.comp
        ((continuous_id.sub (continuous_const (y := b i))).div_const (2 * a i))).subtype_val
    obtain ⟨u, hu⟩ := (Set.finite_range fun i => lo i * (2 * a i) + b i).bddBelow
    obtain ⟨w, hw⟩ := (Set.finite_range fun i => hi i * (2 * a i) + b i).bddAbove
    have hl : supply u = ∑ i, lo i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : (u - b i) / (2 * a i) ≤ lo i :=
        (div_le_iff₀ (mul_pos two_pos (ha i))).mpr
          (sub_le_iff_le_add.mpr (hu (Set.mem_range_self i)))
      rw [dispatch, Set.projIcc_of_le_left (hlim i) h]
    have hh : supply w = ∑ i, hi i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h : hi i ≤ (w - b i) / (2 * a i) :=
        (le_div_iff₀ (mul_pos two_pos (ha i))).mpr
          (le_sub_iff_add_le.mpr (hw (Set.mem_range_self i)))
      rw [dispatch, Set.projIcc_of_right_le (hlim i) h]
    apply intermediate_value_univ u w hcont
    rwa [hl, hh, Set.mem_Icc]

-- Clipping from below makes both factors nonnegative, clipping from above makes
-- both nonpositive, and an unclipped response has marginal cost equal to the price.
private lemma marginal_sign {α β l u t y : ℝ} (hα : 0 < α) (hlu : l ≤ u)
    (hy : y ∈ Set.Icc l u) :
    let x : ℝ := Set.projIcc l u hlu ((t - β) / (2 * α))
    0 ≤ (2 * α * x + β - t) * (y - x) := by
  have hpos := mul_pos two_pos hα
  dsimp only
  rcases le_total ((t - β) / (2 * α)) l with hl | hl
  · rw [Set.projIcc_of_le_left hlu hl]
    exact mul_nonneg (by dsimp; linarith [(div_le_iff₀ hpos).mp hl]) (sub_nonneg.mpr hy.1)
  rcases le_total u ((t - β) / (2 * α)) with hu | hu
  · rw [Set.projIcc_of_right_le hlu hu]
    exact mul_nonneg_of_nonpos_of_nonpos
      (by dsimp; linarith [(le_div_iff₀ hpos).mp hu]) (sub_nonpos.mpr hy.2)
  rw [Set.projIcc_of_mem hlu ⟨hl, hu⟩]
  simp only [mul_div_cancel₀ _ hpos.ne', sub_add_cancel, sub_self, zero_mul, le_refl]

/-- For positive quadratic coefficients, ordered limits and a clearing price, every
feasible alternative costs at least the dispatch cost plus the sum of squared output
changes weighted by the quadratic coefficients. Derived here by expanding each cost. -/
lemma cost_gap (ha : ∀ i, 0 < a i) (hlim : lo ≤ hi) (c : ι → ℝ)
    (hclear : ∑ i, dispatch a b hlim price i = d) {q : ι → ℝ} (hq : q ∈ feasible lo hi d) :
    cost a b c (dispatch a b hlim price) + ∑ i, a i * (q i - dispatch a b hlim price i) ^ 2 ≤
      cost a b c q := by
  let p := dispatch a b hlim price
  have h (i : ι) :
      a i * p i ^ 2 + b i * p i + c i + a i * (q i - p i) ^ 2 + price * (q i - p i) ≤
        a i * q i ^ 2 + b i * q i + c i := by
    have hs : 0 ≤ (2 * a i * p i + b i - price) * (q i - p i) :=
      marginal_sign (ha i) (hlim i) (hq.1 i)
    linarith only [hs]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hq.2, show ∑ i, p i = d from hclear, sub_self, mul_zero,
    add_zero] at hsum
  exact hsum

/-- For positive quadratic coefficients and ordered limits, fix any price clearing
demand. A feasible schedule minimizes total cost exactly when it equals the dispatch
at that price. Derived here from the weighted cost gap. -/
lemma isMinOn_iff_eq_dispatch (ha : ∀ i, 0 < a i) (hlim : lo ≤ hi) (c : ι → ℝ)
    (hclear : ∑ i, dispatch a b hlim price i = d) {q : ι → ℝ} (hq : q ∈ feasible lo hi d) :
    IsMinOn (cost a b c) (feasible lo hi d) q ↔ q = dispatch a b hlim price := by
  let p := dispatch a b hlim price
  have hn (y : ι → ℝ) (i : ι) : 0 ≤ a i * (y i - p i) ^ 2 :=
    mul_nonneg (ha i).le (sq_nonneg _)
  constructor
  · intro hmin
    have hp : p ∈ feasible lo hi d :=
      ⟨fun i => (Set.projIcc _ _ (hlim i) _).property, hclear⟩
    have hle := (cost_gap ha hlim c hclear hq).trans (isMinOn_iff.mp hmin p hp)
    have he : ∑ i, a i * (q i - p i) ^ 2 = 0 :=
      le_antisymm ((add_le_iff_nonpos_right _).mp hle) (Finset.sum_nonneg fun i _ => hn q i)
    funext i
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hn q j).mp he i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (ha i).ne'))
  · rintro rfl
    refine isMinOn_iff.mpr fun y hy => ?_
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hn y i)).trans
      (cost_gap ha hlim c hclear hy)

/-- For ordered generator limits and positive quadratic coefficients, a unique
minimum-cost feasible schedule exists exactly for demands in the closed aggregate
capacity interval. This concerns the schedule alone. Clearing prices may be nonunique.
Derived here from the clearing-price criterion and the cost gap. -/
lemma existsUnique_optimal_iff (ha : ∀ i, 0 < a i) (b c : ι → ℝ) (hlim : lo ≤ hi)
    (d : ℝ) :
    (∃! p, p ∈ feasible lo hi d ∧ IsMinOn (cost a b c) (feasible lo hi d) p) ↔
      (∑ i, lo i) ≤ d ∧ d ≤ ∑ i, hi i := by
  constructor
  · rintro ⟨p, ⟨⟨hp, rfl⟩, _⟩, _⟩
    exact ⟨Finset.sum_le_sum fun i _ => (hp i).1, Finset.sum_le_sum fun i _ => (hp i).2⟩
  · intro hd
    obtain ⟨t, ht⟩ := (exists_clearing_price_iff ha b hlim d).mpr hd
    let p := dispatch a b hlim t
    have hp : p ∈ feasible lo hi d :=
      ⟨fun i => (Set.projIcc _ _ (hlim i) _).property, ht⟩
    exact ⟨p, ⟨hp, (isMinOn_iff_eq_dispatch ha hlim c ht hp).mpr rfl⟩,
      fun q hq => (isMinOn_iff_eq_dispatch ha hlim c ht hq.1).mp hq.2⟩

end PhyslibExt.Circuits.QuadraticDispatch
