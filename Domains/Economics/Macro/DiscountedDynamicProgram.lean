/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# Infinite-horizon discounted dynamic programming

A stationary deterministic program chooses an infinite feasible sequence of states and takes
its value to be the supremum of discounted returns, not a maximum. The period-return bound
applies only on feasible transitions; no finiteness, closedness or continuity is imposed on the
feasibility correspondence.

## Reference

* Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic
  Dynamics*, Harvard University Press (1989), §§4.1–4.2, Assumptions 4.1–4.4 and equations (1)–(3),
  [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76).
-/

@[expose] public section

open Set
open scoped BigOperators

namespace Domains.Economics.Macro

/-- A stationary discounted program on a nonempty convex set of states in `ℝ^d`. Each state has
some feasible successor. Period returns are bounded in absolute value by `returnBound` on feasible
transitions only, and `0 < discount < 1`. Source: Stokey, Lucas and Prescott (1989), §§4.1–4.2.
-/
structure DiscountedDynamicProgram (d : ℕ) where
  /-- The state space, as a subset of the Euclidean coordinate space. -/
  stateSpace : Set (EuclideanSpace ℝ (Fin d))
  /-- There is at least one state. -/
  stateSpace_nonempty : stateSpace.Nonempty
  /-- The state space is convex. -/
  stateSpace_convex : Convex ℝ stateSpace
  /-- The feasible successors of the current state. -/
  successors : stateSpace → Set stateSpace
  /-- Every set of feasible successors is nonempty. -/
  successors_nonempty : ∀ x, (successors x).Nonempty
  /-- The period return of a transition. -/
  periodReturn : stateSpace → stateSpace → ℝ
  /-- A common bound for the absolute period return along feasible transitions. -/
  returnBound : ℝ
  /-- The bound need not hold on infeasible transitions. -/
  abs_periodReturn_le : ∀ x y, y ∈ successors x → |periodReturn x y| ≤ returnBound
  /-- The per-period discount factor. -/
  discount : ℝ
  /-- Discounting is strict, and future returns carry positive weight. -/
  discount_mem : discount ∈ Ioo 0 1

namespace DiscountedDynamicProgram

variable {d : ℕ} (P : DiscountedDynamicProgram d)

/-- The graph of the feasibility correspondence consists of pairs `(x,y)` with `y` a feasible
successor of `x`. Source: Stokey, Lucas and Prescott (1989), §4.1. -/
def feasibleTransitions : Set (P.stateSpace × P.stateSpace) :=
  {p | p.2 ∈ P.successors p.1}

/-- The feasible plans from `x₀` are infinite sequences that start at `x₀` and follow the graph of
the correspondence at each natural-numbered period. Source: Stokey, Lucas and Prescott (1989),
§4.1. -/
def feasiblePlans (x₀ : P.stateSpace) : Set (ℕ → P.stateSpace) :=
  {x | x 0 = x₀ ∧ ∀ t, (x t, x (t + 1)) ∈ P.feasibleTransitions}

/-- Every initial state has a feasible infinite plan. Derived here from the source's assumption
that every state has at least one successor. -/
theorem feasiblePlans_nonempty (x₀ : P.stateSpace) : (P.feasiblePlans x₀).Nonempty := by
  let next (x : P.stateSpace) : P.stateSpace := Classical.choose (P.successors_nonempty x)
  let x : ℕ → P.stateSpace := Nat.rec x₀ (fun _ y => next y)
  exact ⟨x, rfl, fun t => Classical.choose_spec (P.successors_nonempty (x t))⟩

private theorem norm_discounted_term_le {x₀ : P.stateSpace} {x : ℕ → P.stateSpace}
    (hx : x ∈ P.feasiblePlans x₀) (t : ℕ) :
    ‖P.discount ^ t * P.periodReturn (x t) (x (t + 1))‖ ≤ P.returnBound * P.discount ^ t := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg P.discount_mem.1.le, mul_comm P.returnBound]
  exact mul_le_mul_of_nonneg_left (P.abs_periodReturn_le _ _ (hx.2 t))
    (pow_nonneg P.discount_mem.1.le t)

/-- The discounted period returns of every feasible plan are absolutely summable. Derived here
by comparison with a geometric series from the bounded-return and discount assumptions of
Stokey, Lucas and Prescott (1989), §§4.1–4.2. -/
theorem summable_abs_return {x₀ : P.stateSpace} {x : ℕ → P.stateSpace}
    (hx : x ∈ P.feasiblePlans x₀) :
    Summable (fun t => |P.discount ^ t * P.periodReturn (x t) (x (t + 1))|) := by
  have hgeo := (summable_geometric_of_lt_one P.discount_mem.1.le P.discount_mem.2).mul_left
    P.returnBound
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun t => ?_) hgeo
  simpa only [Real.norm_eq_abs] using P.norm_discounted_term_le hx t

/-- The absolute discounted return of any feasible plan is at most `returnBound / (1-discount)`.
Derived here using the geometric bound under the assumptions of Stokey, Lucas and Prescott (1989),
§§4.1–4.2. -/
theorem abs_return_le {x₀ : P.stateSpace} {x : ℕ → P.stateSpace} (hx : x ∈ P.feasiblePlans x₀) :
    |∑' t, P.discount ^ t * P.periodReturn (x t) (x (t + 1))| ≤
      P.returnBound / (1 - P.discount) := by
  have hgeo := summable_geometric_of_lt_one P.discount_mem.1.le P.discount_mem.2
  have hsum := P.summable_abs_return hx
  calc
    _ ≤ ∑' t, |P.discount ^ t * P.periodReturn (x t) (x (t + 1))| := by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := fun t => P.discount ^ t * P.periodReturn (x t) (x (t + 1)))
          (by simpa only [Real.norm_eq_abs] using hsum)
    _ ≤ ∑' t, P.returnBound * P.discount ^ t :=
      hsum.tsum_le_tsum (fun t => by
        simpa only [Real.norm_eq_abs] using P.norm_discounted_term_le hx t) (hgeo.mul_left _)
    _ = P.returnBound / (1 - P.discount) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one P.discount_mem.1.le P.discount_mem.2,
        div_eq_mul_inv]

/-- The sequential value from `x₀` is the supremum of discounted returns over all feasible
infinite plans from that state. No attainment of the supremum is asserted. Source: Stokey, Lucas
and Prescott (1989), §§4.1–4.2. -/
noncomputable def value (x₀ : P.stateSpace) : ℝ :=
  ⨆ x : P.feasiblePlans x₀, ∑' t, P.discount ^ t * P.periodReturn (x.val t) (x.val (t + 1))

/-- The sequential value is bounded in absolute value by `returnBound / (1-discount)`, uniformly
in the initial state. Derived here from the bounded-return assumptions of Stokey, Lucas and
Prescott (1989), §§4.1–4.2. -/
theorem abs_value_le (x₀ : P.stateSpace) : |P.value x₀| ≤ P.returnBound / (1 - P.discount) := by
  let V (x : P.feasiblePlans x₀) : ℝ :=
    ∑' t, P.discount ^ t * P.periodReturn (x.val t) (x.val (t + 1))
  let b := P.returnBound / (1 - P.discount)
  have hV (x : P.feasiblePlans x₀) : -b ≤ V x ∧ V x ≤ b := abs_le.mp (P.abs_return_le x.property)
  have hb : BddAbove (range V) := ⟨b, fun _ ⟨x, hx⟩ => hx ▸ (hV x).2⟩
  obtain ⟨x, hx⟩ := P.feasiblePlans_nonempty x₀
  let : Nonempty (P.feasiblePlans x₀) := ⟨⟨x, hx⟩⟩
  change |⨆ x, V x| ≤ b
  exact abs_le.mpr ⟨le_ciSup_of_le hb ⟨x, hx⟩ (hV ⟨x, hx⟩).1, ciSup_le fun y => (hV y).2⟩

end DiscountedDynamicProgram

end Domains.Economics.Macro
