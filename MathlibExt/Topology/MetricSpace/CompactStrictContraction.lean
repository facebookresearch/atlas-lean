/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The compact fixed-point theorem

A self-map of a nonempty compact metric space that strictly decreases every positive
distance has a unique fixed point attracting every orbit. No uniform contraction factor or
geometric rate of convergence is assumed.
-/

public section

open Function Filter Set Topology

namespace Metric

/-- **Compact fixed-point theorem.** Let $f$ be a self-map of a nonempty compact metric space.
If $d(f(x),f(y))<d(x,y)$ for every $x\ne y$, then $f$ has a unique fixed point $z$, and
$f^n(x)\to z$ for every starting point $x$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §5.2.1, Theorem 5.2.2, p. 102. The chapter notes on p. 112
attribute this theorem to Edelstein. Here the space is explicitly nonempty. -/
theorem exists_fixedPoint_tendsto_iterate_of_dist_lt {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (f : X → X) (hf : ∀ x y, x ≠ y → dist (f x) (f y) < dist x y) :
    ∃ z, IsFixedPt f z ∧ (∀ y, IsFixedPt f y → y = z) ∧
      ∀ x, Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 z) := by
  have hle (x y) : dist (f x) (f y) ≤ dist x y := by
    obtain rfl | h := eq_or_ne x y
    · simp
    · exact (hf x y h).le
  have hc := (LipschitzWith.mk_one hle).continuous
  obtain ⟨z, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_id.dist hc).continuousOn
  have hz : IsFixedPt f z := by
    by_contra h
    exact (hf z (f z) (Ne.symm h)).not_ge ((isMinOn_univ_iff.mp hmin) (f z))
  refine ⟨z, hz, fun y hy => ?_, fun x => ?_⟩
  · by_contra h
    have := hf y z h
    simp only [hy.eq, hz.eq, lt_self_iff_false] at this
  · let u (n : ℕ) := f^[n] x
    let r (n : ℕ) := dist (u n) z
    have step (n : ℕ) : u (n + 1) = f (u n) := iterate_succ_apply' f n x
    have hanti : Antitone r := antitone_nat_of_succ_le fun n => by
      simpa only [r, step, hz.eq] using hle (u n) z
    have hr := tendsto_atTop_ciInf hanti (show BddBelow (range r) from
      ⟨0, fun _ ⟨n, hn⟩ => hn ▸ dist_nonneg⟩)
    obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq u
    have hd : dist y z = ⨅ n, r n :=
      tendsto_nhds_unique (hy.dist (tendsto_const_nhds (x := z))) (hr.comp hφ.tendsto_atTop)
    have hnext : Tendsto (fun n => r (φ n + 1)) atTop (𝓝 (dist (f y) z)) := by
      simpa only [r, step, comp_apply] using
        ((hc.tendsto y).comp hy).dist (tendsto_const_nhds (x := z))
    have hd' : dist (f y) z = ⨅ n, r n :=
      tendsto_nhds_unique hnext (hr.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
    have he : y = z := by
      by_contra h
      have := hf y z h
      simp only [hz.eq, hd, hd', lt_self_iff_false] at this
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [← hd, he, dist_self] using hr

end Metric
