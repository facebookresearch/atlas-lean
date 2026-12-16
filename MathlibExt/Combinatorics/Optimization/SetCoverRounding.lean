/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Optimal fractional set covers

Let $S_j \subseteq E$, for $j$ in a finite index set $J$, be finite subsets of a ground set $E$,
with weights $w_j \ge 0$. The linear-programming relaxation of minimum-weight set cover asks for
$x \in \mathbb{R}^J$ of least weight $\sum_j w_j x_j$ subject to $x_j \ge 0$ for every $j$ and
$\sum_{j : e \in S_j} x_j \ge 1$ for every $e \in E$; such an $x$ is a *fractional cover*. When
every element lies in some set, a fractional cover of least weight exists. Rounding it is
`Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover`, stated for the hypergraph
whose vertices are the indices $j$ and whose edges are the sets $\{j : e \in S_j\}$.

## Main results

* `exists_isMinOn_fractionalCover`: if every element lies in some set and $w \ge 0$, some
  fractional cover has weight at most the weight of every fractional cover.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press (2011): §1.2, the integer program (1.1) and its relaxation (1.2), p. 18.
-/

open Finset

namespace MathlibExt.Combinatorics.Optimization.SetCoverRounding

@[expose] public section

variable {E J : Type*} [Fintype J] [DecidableEq E]

/-- **Existence of an optimal fractional cover** (Williamson–Shmoys, relaxation (1.2)). Let
$S_j \subseteq E$, for $j$ in a finite index set $J$, be finite sets such that every element
$e \in E$ lies in some $S_j$, and let $w \in \mathbb{R}^J$ satisfy $w_j \ge 0$ for every $j$.
Then there is $x \in \mathbb{R}^J$ with $x_j \ge 0$ for every $j$ and
$\sum_{j : e \in S_j} x_j \ge 1$ for every $e$, such that $\sum_j w_j x_j \le \sum_j w_j y_j$
for every $y \in \mathbb{R}^J$ with the same two properties.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press (2011), §1.2, the linear program (1.2) and the remark that the constraints
$x_j \le 1$ are redundant, p. 18. -/
theorem exists_isMinOn_fractionalCover (S : J → Finset E) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hS : ∀ e, ∃ j, e ∈ S j) :
    ∃ x : J → ℝ, ((∀ j, 0 ≤ x j) ∧ ∀ e, 1 ≤ ∑ j with e ∈ S j, x j) ∧
      ∀ y : J → ℝ, (∀ j, 0 ≤ y j) → (∀ e, 1 ≤ ∑ j with e ∈ S j, y j) →
        ∑ j, w j * x j ≤ ∑ j, w j * y j := by
  set K : Set (J → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) ∩
    ⋂ e, {x | 1 ≤ ∑ j with e ∈ S j, x j} with hKdef
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_iInter fun e => isClosed_le continuous_const
      (continuous_finsetSum _ fun j _ => continuous_apply j))
  have hone : (fun _ => (1 : ℝ)) ∈ K := by
    refine ⟨fun j _ => ⟨zero_le_one, le_rfl⟩, Set.mem_iInter.mpr fun e => ?_⟩
    obtain ⟨j, hj⟩ := hS e
    exact Finset.single_le_sum (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  obtain ⟨x, hxK, hmin⟩ := hK.exists_isMinOn ⟨_, hone⟩
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).continuousOn
  refine ⟨x, ⟨fun j => (hxK.1 j (Set.mem_univ j)).1, fun e => Set.mem_iInter.mp hxK.2 e⟩,
    fun y hy0 hy => ?_⟩
  have hy'K : (fun j => min (y j) 1) ∈ K := by
    refine ⟨fun j _ => ⟨le_min (hy0 j) zero_le_one, min_le_right _ _⟩,
      Set.mem_iInter.mpr fun e => ?_⟩
    change 1 ≤ ∑ j with e ∈ S j, min (y j) 1
    by_cases h : ∃ j, e ∈ S j ∧ 1 ≤ y j
    · obtain ⟨j, hj, hyj⟩ := h
      calc (1 : ℝ) = min (y j) 1 := (min_eq_right hyj).symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => min (y j) 1)
            (fun i _ => le_min (hy0 i) zero_le_one)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    · simp only [not_exists, not_and, not_le] at h
      calc (1 : ℝ) ≤ ∑ j with e ∈ S j, y j := hy e
        _ = ∑ j with e ∈ S j, min (y j) 1 :=
            Finset.sum_congr rfl fun j hj =>
              (min_eq_left (h j (Finset.mem_filter.mp hj).2).le).symm
  calc ∑ j, w j * x j ≤ ∑ j, w j * min (y j) 1 := isMinOn_iff.mp hmin _ hy'K
    _ ≤ ∑ j, w j * y j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw j)

end

end MathlibExt.Combinatorics.Optimization.SetCoverRounding
