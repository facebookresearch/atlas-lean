/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # A total measurable limit for sequences of real observations -/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace MeasureTheory

-- Take the limit when the observations form a Cauchy sequence, and return zero otherwise.
noncomputable def realObservationLimit {E : Type*} (g : ℕ → E → ℝ) (x : E) : ℝ := by
  classical
  exact if CauchySeq (fun n ↦ g n x) then limUnder atTop (fun n ↦ g n x) else 0

lemma realObservationLimit_eq_of_tendsto {E : Type*} {g : ℕ → E → ℝ} {x : E} {y : ℝ}
    (h : Tendsto (fun n ↦ g n x) atTop (𝓝 y)) : realObservationLimit g x = y := by
  unfold realObservationLimit
  rw [ite_eq_left h.cauchySeq]
  exact h.limUnder_eq

lemma tendsto_realObservationLimit_of_cauchy {E : Type*} {g : ℕ → E → ℝ} {x : E}
    (h : CauchySeq (fun n ↦ g n x)) :
    Tendsto (fun n ↦ g n x) atTop (𝓝 (realObservationLimit g x)) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h
  rwa [realObservationLimit_eq_of_tendsto hy]

lemma measurableSet_realObservationCauchy {E : Type*} [MeasurableSpace E]
    {g : ℕ → E → ℝ} (hg : ∀ n, Measurable (g n)) :
    MeasurableSet {x | CauchySeq (fun n ↦ g n x)} := by
  let R := Ioi (0 : ℚ)
  let A (e : R) (n : ℕ) (i j : Ici n) := {x | dist (g i.val x) (g j.val x) < (e.val : ℝ)}
  have hA (e : R) (n : ℕ) (i j : Ici n) : MeasurableSet (A e n i j) :=
    measurableSet_lt ((hg i.val).dist (hg j.val)) measurable_const
  have he : {x | CauchySeq (fun n ↦ g n x)} =
      ⋂ e : R, ⋃ n, ⋂ i : Ici n, ⋂ j : Ici n, A e n i j := by
    ext x
    simp only [mem_iInter, mem_iUnion, A]
    change CauchySeq (fun n ↦ g n x) ↔
      ∀ e : R, ∃ n, ∀ i j : Ici n, dist (g i.val x) (g j.val x) < (e.val : ℝ)
    rw [Metric.cauchySeq_iff]
    constructor
    · intro h e
      obtain ⟨n, hn⟩ := h (e.val : ℝ) (Rat.cast_pos.mpr e.2)
      exact ⟨n, fun i j ↦ hn i.val i.2 j.val j.2⟩
    · intro h ε hε
      obtain ⟨e, hpos, hlt⟩ := exists_rat_btwn hε
      have he : e ∈ R := Rat.cast_pos.mp hpos
      obtain ⟨n, hn⟩ := h ⟨e, he⟩
      exact ⟨n, fun i hi j hj ↦ (hn ⟨i, hi⟩ ⟨j, hj⟩).trans hlt⟩
  rw [he]
  exact MeasurableSet.iInter fun e ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ hA e n i j

/-- **Measurability of the real pointwise limit with a fallback value.**
Let $g_n:E\to\mathbb R$ be measurable on a measurable space $E$ for every $n\in\mathbb N$.
The function equal to $\lim_n g_n(x)$ when $(g_n(x))_n$ is Cauchy and to $0$ otherwise is
measurable on $E$. The limit in the Cauchy case is taken in the real numbers.

Source: derived here from the countable Cauchy criterion and measurability of limits. -/
theorem measurable_realObservationLimit {E : Type*} [MeasurableSpace E]
    {g : ℕ → E → ℝ} (hg : ∀ n, Measurable (g n)) : Measurable (realObservationLimit g) := by
  classical
  let q (n : ℕ) (x : E) := if CauchySeq (fun j ↦ g j x) then g n x else 0
  have hq (n : ℕ) : Measurable (q n) :=
    Measurable.ite (measurableSet_realObservationCauchy hg) (hg n) measurable_const
  refine measurable_of_tendsto_metrizable hq (tendsto_pi_nhds.mpr fun x ↦ ?_)
  by_cases h : CauchySeq (fun n ↦ g n x)
  · obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete h
    rw [realObservationLimit_eq_of_tendsto hy]
    simpa only [q, ite_eq_left h] using hy
  · have he : realObservationLimit g x = 0 := by unfold realObservationLimit; exact ite_eq_right h
    rw [he]
    simpa only [q, ite_eq_right h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

end MeasureTheory
