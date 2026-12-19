/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

/-!
# Point evaluations in the dual of the space of continuous functions

A continuous function on a compact Hausdorff space can interpolate prescribed signs at any
finite set of points while staying in the real unit ball. Thus distinct evaluations do not
approach one another in operator norm, even when their values approach one another on every
fixed continuous function.
-/

public section

open Set Filter Topology
open scoped BigOperators

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private theorem exists_sign_test (s : Finset X) (a : X → ℝ) :
    ∃ g : C(X, ℝ), ‖g‖ ≤ 1 ∧ ∀ x ∈ s, a x * g x = |a x| := by
  classical
  let N := s.filter fun x ↦ a x < 0
  let P := s.filter fun x ↦ 0 ≤ a x
  have hd : Disjoint (N : Set X) (P : Set X) := Set.disjoint_left.mpr (fun _ hn hp ↦
    (Finset.mem_filter.mp hn).2.not_ge (Finset.mem_filter.mp hp).2)
  obtain ⟨u, hN, hP, hu⟩ := exists_continuous_zero_one_of_isClosed N.finite_toSet.isClosed
    P.finite_toSet.isClosed hd
  let g : C(X, ℝ) := ⟨fun x ↦ 2 * u x - 1, by fun_prop⟩
  refine ⟨g, (g.norm_le zero_le_one).mpr ?_, ?_⟩
  · intro x
    change |2 * u x - 1| ≤ 1
    exact abs_le.mpr ⟨by linarith [(hu x).1], by linarith [(hu x).2]⟩
  · intro x hx
    change a x * (2 * u x - 1) = |a x|
    rcases lt_or_ge (a x) 0 with hn | hp
    · have hz : u x = 0 := hN (Finset.mem_filter.mpr ⟨hx, hn⟩)
      simp [hz, abs_of_neg hn]
    · have ho : u x = 1 := hP (Finset.mem_filter.mpr ⟨hx, hp⟩)
      norm_num [ho, abs_of_nonneg hp]

/-- **Operator norm of a finite signed sum of point evaluations.**
Let $X$ be compact Hausdorff, $S\subseteq X$ finite, and $a_x$ real. On the space of
continuous real functions with the supremum norm, the functional taking $f$ to
$\sum_{x\in S} a_x f(x)$ has operator norm $\sum_{x\in S}|a_x|$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.11(a,b), p. 294,
https://www.jirka.org/ra/, poses the supremum metric and continuity of individual point
evaluations for a compact metric domain, not the norm identity for their signed sums. -/
theorem norm_sum_smul_evalCLM (s : Finset X) (a : X → ℝ) :
    ‖∑ x ∈ s, a x • (evalCLM ℝ x : C(X, ℝ) →L[ℝ] ℝ)‖ = ∑ x ∈ s, |a x| := by
  let L := ∑ x ∈ s, a x • (evalCLM ℝ x : C(X, ℝ) →L[ℝ] ℝ)
  have hL (f : C(X, ℝ)) : L f = ∑ x ∈ s, a x * f x := by
    simp [L]
  change ‖L‖ = _
  apply le_antisymm
  · apply L.opNorm_le_bound (Finset.sum_nonneg fun x _ ↦ abs_nonneg (a x))
    intro f
    rw [hL, Real.norm_eq_abs, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ s).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (abs_nonneg _)
  · obtain ⟨g, hg, hsign⟩ := exists_sign_test s a
    have he : L g = ∑ x ∈ s, |a x| := (hL g).trans (Finset.sum_congr rfl hsign)
    calc
      _ = L g := he.symm
      _ ≤ ‖L g‖ := le_abs_self _
      _ ≤ ‖L‖ * ‖g‖ := L.le_opNorm g
      _ ≤ ‖L‖ := mul_le_of_le_one_right L.opNorm_nonneg hg

/-- **Distinct point evaluations are at distance two in operator norm.**
For two different points $x,y$ of a compact Hausdorff space, the evaluations $f\mapsto f(x)$
and $f\mapsto f(y)$ on its continuous real functions have operator-norm distance exactly two.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.11(b), p. 294,
https://www.jirka.org/ra/, asks about continuity of evaluation at a fixed point, not how
evaluation changes as the point varies. -/
theorem dist_evalCLM_of_ne {x y : X} (hxy : x ≠ y) :
    dist (evalCLM ℝ x : C(X, ℝ) →L[ℝ] ℝ) (evalCLM ℝ y) = 2 := by
  classical
  have h := norm_sum_smul_evalCLM {x, y} (fun z ↦ if z = x then 1 else -1)
  rw [dist_eq_norm (evalCLM ℝ x : C(X, ℝ) →L[ℝ] ℝ) (evalCLM ℝ y)]
  have hn := neg_one_smul ℝ (evalCLM ℝ y : C(X, ℝ) →L[ℝ] ℝ)
  simpa [Finset.sum_pair hxy, hxy.symm, sub_eq_add_neg, hn, one_add_one_eq_two] using h

/-- **Operator-norm convergence of point evaluations means eventual equality of their points.**
Let $x_i$ be points in a compact Hausdorff space and fix $x$. Along any filter of indices,
the evaluation functionals at $x_i$ converge in operator norm to evaluation at $x$ if and
only if $x_i=x$ eventually. This differs from testing convergence on each fixed function.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.5, Exercise 7.5.11(b), p. 294,
https://www.jirka.org/ra/, poses continuity in the function variable for a fixed point. -/
theorem tendsto_evalCLM_iff_eventuallyEq {ι : Type*} {F : Filter ι} (u : ι → X) (x : X) :
    Tendsto (fun i ↦ (evalCLM ℝ (u i) : C(X, ℝ) →L[ℝ] ℝ)) F (𝓝 (evalCLM ℝ x)) ↔
      ∀ᶠ i in F, u i = x := by
  constructor
  · intro h
    have h' := (Metric.tendsto_nhds (u := fun i ↦ (evalCLM ℝ (u i) : C(X, ℝ) →L[ℝ] ℝ))
      (a := evalCLM ℝ x)).mp h 1 zero_lt_one
    filter_upwards [h'] with i hi
    by_contra hn
    exact (by norm_num : ¬ (2 : ℝ) < 1) ((dist_evalCLM_of_ne hn).symm.trans_lt hi)
  · intro h
    exact tendsto_const_nhds.congr' (h.mono fun i hi ↦ congrArg (evalCLM ℝ) hi.symm)

end ContinuousMap
