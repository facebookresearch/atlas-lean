/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.MetricSpace.CollapseDistance
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic

/-! # Cauchy sequences in the metric collapse -/
noncomputable section
open Metric TopologicalSpace Set Function Filter Topology
namespace MetricCollapse
variable {X : Type*} [MetricSpace X] (A : Closeds X) [Nonempty A]

public theorem tendsto_vertex_iff (x : ℕ → X) :
    Tendsto (project A ∘ x) atTop (𝓝 .vertex) ↔ Tendsto (fun n ↦ infDist (x n) A) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]; simp only [comp_apply, dist_vertex]

/-- **Cauchy sequences of classes in a metric collapse.**
Let $A$ be a nonempty closed subset of a metric space $X$, and let $X/A$ be $X$ with $A$ collapsed
to one point, with distance $d_A([x],[y]) = \min\{d(x,y),\ d(x,A)+d(y,A)\}$.
For a sequence $(x_n)$ in $X$, the sequence of classes $([x_n])$ is Cauchy in $X/A$ if and only
if $(x_n)$ is Cauchy in $X$ or $d(x_n,A) \to 0$.

Source: Derived here for the one-set collapse in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, *Elementary Topology: Problem Textbook*, English author edition, §22′2,
p. 117 ([PDF](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)). -/
public theorem cauchy_project_iff (x : ℕ → X) : CauchySeq (project A ∘ x) ↔
    CauchySeq x ∨ Tendsto (fun n ↦ infDist (x n) A) atTop (𝓝 0) := by
  constructor
  · intro hc
    have uc : UniformContinuous (fun p : Space A ↦ dist p .vertex) :=
      uniformContinuous_id.dist uniformContinuous_const
    have hd := uc.comp_cauchySeq hc
    simp only [comp_def, dist_vertex] at hd
    obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete hd
    by_cases e : r = 0
    · exact Or.inr (e ▸ hr)
    · left
      have pos : 0 < r := lt_of_le_of_ne (ge_of_tendsto' hr fun _ ↦ infDist_nonneg) (Ne.symm e)
      -- A positive limiting distance keeps the tail away from the collapsed point.
      have tail := eventually_atTop.mp (hr.eventually (lt_mem_nhds (half_lt_self pos)))
      obtain ⟨N, hN⟩ := tail
      apply Metric.cauchySeq_iff.mpr; intro ε hε
      obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hc (min ε (r / 2)) (lt_min hε (half_pos pos))
      refine ⟨max M N, fun i hi j hj ↦ ?_⟩
      have small := hM i ((le_max_left ..).trans hi) j ((le_max_left ..).trans hj)
      simp only [comp_apply, dist_project, min_lt_iff] at small
      rcases small with direct | through
      · exact direct.trans_le (min_le_left ..)
      · have far := hN i ((le_max_right ..).trans hi)
        have near := through.trans_le (min_le_right ..)
        exact (not_lt_of_ge (le_add_of_nonneg_right infDist_nonneg) (near.trans far)).elim
  · rintro (h | h)
    · exact (project_lipschitz A).uniformContinuous.comp_cauchySeq h
    · exact ((tendsto_vertex_iff A x).mpr h).cauchySeq

/-- **Collapsing a nonempty closed set preserves metric completeness.**
The metric collapse of any nonempty closed subset of a complete metric space is complete.

Source: Derived here for the one-set collapse in O. Viro, O. Ivanov, N. Netsvetaev and
V. Kharlamov, *Elementary Topology: Problem Textbook*, English author edition, §22′2,
p. 117 ([PDF](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf)). -/
public theorem complete_of_complete [CompleteSpace X] : CompleteSpace (Space A) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    choose x hx using fun n ↦ project_surjective A (u n)
    obtain rfl : project A ∘ x = u := funext hx
    rcases (cauchy_project_iff A x).mp hu with h | h
    · obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h
      exact ⟨project A z, ((project_lipschitz A).continuous.tendsto z).comp hz⟩
    · exact ⟨.vertex, (tendsto_vertex_iff A x).mpr h⟩

attribute [instance] complete_of_complete

end MetricCollapse
end
