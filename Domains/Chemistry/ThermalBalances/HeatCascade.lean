/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# Minimum hot utility of a heat cascade

For finitely many temperature intervals in hot-to-cold order, with positive widths and
nonnegative aggregate hot and cold capacity-flow rates in compatible units, the sensible-heat
surplus is width times the difference of the hot and cold capacity-flow rates. The largest prefix
deficit (or zero if there is no deficit) is the least nonnegative top input that keeps every
boundary residual nonnegative, including at the top and bottom. The bottom residual is the
cold utility at this input, and zero residual marks a pinch. With no intervals, both targets
are zero and the sole boundary is a pinch. The model excludes latent heat, losses, exchanger
network synthesis, and area and cost targeting.

## References

- Dr. B. Mohanty, *Process Integration*, NPTEL course 103107094, Module 4, Lecture 11,
  *Problem Table Algorithm – 1st Part*, Fig. 4.8 and its discussion (PDF pp. 6–7).
  <https://archive.nptel.ac.in/content/storage2/courses/103107094/module4/lecture2/lecture2.pdf>
- Dr. B. Mohanty, *Process Integration*, NPTEL course 103107094, Module 4, Lecture 13,
  *Problem Table Algorithm – 2nd Part*, Tables 4.7–4.9 (PDF pp. 4–5), up to the
  single hot-utility correction. Here an interval surplus is positive, the opposite
  sign to the tables' net heat load.
  <https://archive.nptel.ac.in/content/storage2/courses/103107094/module4/lecture4/lecture4.pdf>
-/

@[expose] public section

namespace Chemistry.HeatIntegration

/-- **Sensible-heat cascade data.** The `n` temperature intervals are indexed from hot to cold.
Each has positive width and nonnegative sums of the capacity-flow rates of its active hot and
cold streams. All values are measured in compatible units. There are no latent-heat terms or
losses. For `n = 0` there are no interval data. -/
structure HeatCascade (n : ℕ) where
  /-- Temperature width of each interval. -/
  width : Fin n → ℝ
  /-- Sum of the active hot streams' capacity-flow rates in each interval. -/
  hotCapacityFlow : Fin n → ℝ
  /-- Sum of the active cold streams' capacity-flow rates in each interval. -/
  coldCapacityFlow : Fin n → ℝ
  /-- Every temperature width is strictly positive. -/
  width_pos : ∀ i, 0 < width i
  /-- The total hot capacity-flow rate can be zero when no hot stream is active. -/
  hotCapacityFlow_nonneg : ∀ i, 0 ≤ hotCapacityFlow i
  /-- The total cold capacity-flow rate can be zero when no cold stream is active. -/
  coldCapacityFlow_nonneg : ∀ i, 0 ≤ coldCapacityFlow i

namespace HeatCascade

variable {n : ℕ}

/-- **Cascade residual.** At boundary `k`, the top input `Q` plus the sum of the first `k`
intervals' sensible-heat surpluses `width i * (hotCapacityFlow i - coldCapacityFlow i)`.
The top boundary `0` has residual `Q`; the bottom boundary `Fin.last n` includes all intervals.
If there are no intervals these boundaries coincide. The formula also accepts signed inputs,
though only nonnegative inputs are eligible hot utilities. -/
noncomputable def residual (cascade : HeatCascade n) (Q : ℝ) (k : Fin (n + 1)) : ℝ :=
  Q + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val),
    cascade.width i * (cascade.hotCapacityFlow i - cascade.coldCapacityFlow i)

/-- **Hot utility target.** The larger of zero and the maximum of the negated zero-input
residuals, taken over every boundary, including the top and bottom. The top boundary always
exists and its zero-input residual is zero, even when `n = 0`. -/
noncomputable def minimumHotUtility (cascade : HeatCascade n) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty (fun k => -cascade.residual 0 k))

/-- **Cold utility target.** The residual at the bottom boundary `Fin.last n` when the top input
is the hot utility target. If there are no intervals this is zero. -/
noncomputable def coldUtility (cascade : HeatCascade n) : ℝ :=
  cascade.residual cascade.minimumHotUtility (Fin.last n)

/-- **Pinch boundary.** A boundary, including either endpoint, is a pinch when its residual at
the hot utility target is zero. In particular, the sole boundary of an empty cascade is a pinch. -/
def IsPinch (cascade : HeatCascade n) (k : Fin (n + 1)) : Prop :=
  cascade.residual cascade.minimumHotUtility k = 0

/-- **Minimum hot utility of a heat cascade.** For `n` hot-to-cold sensible-heat intervals of
positive widths and nonnegative aggregate hot and cold capacity-flow rates in compatible units,
write `d i = width i * (hotCapacityFlow i - coldCapacityFlow i)` and
`R(Q, k) = Q + ∑_{i < k} d i`. The least `Q ≥ 0` with `R(Q, k) ≥ 0` at every boundary
`0 ≤ k ≤ n` is `max 0 (max_k (-R(0, k)))`. The final residual at this input is `coldUtility`;
`IsPinch` means zero residual at that input. For `n = 0`, the sole boundary has residual `Q`,
so both utility targets are zero and that boundary is a pinch.

Source: Dr. B. Mohanty, *Process Integration*, NPTEL course 103107094, Module 4, Lecture 11,
Fig. 4.8 and PDF p. 7; Lecture 13, Tables 4.7–4.9, using the opposite sign to the tabulated net
heat load. -/
theorem isLeast_feasible_hot_utility (cascade : HeatCascade n) :
    IsLeast {Q : ℝ | 0 ≤ Q ∧ ∀ k, 0 ≤ cascade.residual Q k} cascade.minimumHotUtility := by
  have hbound (Q : ℝ) (k : Fin (n + 1)) :
      -cascade.residual 0 k ≤ Q ↔ 0 ≤ cascade.residual Q k := by
    simp only [residual, zero_add, neg_le_iff_add_nonneg]
  refine ⟨⟨le_max_left _ _, fun k => (hbound _ k).mp ?_⟩, ?_⟩
  · exact (Finset.le_sup' (fun j => -cascade.residual 0 j) (Finset.mem_univ k)).trans
      (le_max_right _ _)
  · intro Q hQ
    exact max_le hQ.1 (Finset.sup'_le _ _ fun k _ => (hbound Q k).mpr (hQ.2 k))

end HeatCascade
end Chemistry.HeatIntegration
