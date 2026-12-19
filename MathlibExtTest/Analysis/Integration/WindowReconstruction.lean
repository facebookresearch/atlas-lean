/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.WindowReconstruction
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Order.ProjIcc

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology

-- Jiří Lebl, Basic Analysis I, v6.3, §5.3, Exercise 5.3.4, p. 205: the primitive based at
-- any point of a closed interval has within-derivative f there, including at the endpoints.
example {f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ Icc a b) (hf : ContinuousOn f (Icc a b)) :
    ∀ x ∈ Icc a b, HasDerivWithinAt (fun y => ∫ t in c..y, f t) (f x) (Icc a b) x := by
  have hab := hc.1.trans hc.2
  let g := IccExtend hab (fun t : Icc a b => f t)
  have hg : Continuous g :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hf)
  have he (x : ℝ) (hx : x ∈ Icc a b) : g x = f x := by simp [g, IccExtend, projIcc_of_mem hab hx]
  have hi (x : ℝ) (hx : x ∈ Icc a b) : (∫ t in c..x, f t) = ∫ t in c..x, g t :=
    integral_congr fun t ht => (he t (uIcc_subset_Icc hc hx ht)).symm
  intro x hx; rw [← he x hx]
  exact (hg.integral_hasStrictDerivAt c x).hasDerivAt.hasDerivWithinAt.congr hi (hi x hx)

-- The two fixed lengths 1 and √2 give uniqueness, but no stability constant at all.
example : let L : Set ℝ := {√2, 1}
    (∀ f : ℝ → ℝ, Continuous f → (∀ l ∈ L, ∀ x, (∫ t in x..x+l, f t) = 0) → f = 0) ∧
      ∀ C : ℝ, ¬ ∀ f : ℝ → ℝ, Continuous f → (∀ l ∈ L, ∀ x, |∫ t in x..x+l, f t| ≤ l) →
        ∀ x, |f x| ≤ C := by
  intro L
  have hp : ∀ l ∈ L, 0 < l := by
    intro l hl; rcases hl with rfl | h
    · positivity
    · rw [mem_singleton_iff] at h; rw [h]; norm_num
  constructor
  · apply (window_uniqueness_iff_dense ⟨1, by simp [L]⟩ hp).mpr
    apply dense_addSubgroupClosure_pair_iff.mpr; simpa using irrational_sqrt_two
  · intro C h
    have hh := ((window_stability_iff hp C).mp h).1
    have hclosed : IsClosed L := Set.Finite.isClosed (toFinite L)
    rw [hclosed.closure_eq] at hh
    exact (lt_irrefl (0 : ℝ)) (hp 0 hh)

-- Equal measurements determine two functions, not just whether one function vanishes.
example {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hirr : Irrational (a / b))
    (h : ∀ l ∈ ({a, b} : Set ℝ), ∀ x, (∫ t in x..x + l, f t) = ∫ t in x..x + l, g t) :
    f = g := by
  have hp : ∀ l ∈ ({a, b} : Set ℝ), 0 < l := by simpa using And.intro ha hb
  apply sub_eq_zero.mp
  apply ((window_uniqueness_iff_dense ⟨a, by simp⟩ hp).mpr
    (dense_addSubgroupClosure_pair_iff.mpr hirr)) _ (hf.sub hg)
  intro l hl x
  change (∫ t in x..x + l, f t - g t) = 0
  rw [integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _), h l hl, sub_self]

-- For commensurable lengths, the first criterion rules out uniqueness.
example : ¬ ∀ f : ℝ → ℝ, Continuous f →
    (∀ l ∈ ({2, 1} : Set ℝ), ∀ x, (∫ t in x..x+l, f t) = 0) → f = 0 := by
  intro h
  have hp : ∀ l ∈ ({2, 1} : Set ℝ), 0 < l := by simp
  have hd := (window_uniqueness_iff_dense ⟨1, by simp⟩ hp).mp h
  have := dense_addSubgroupClosure_pair_iff.mp hd; norm_num at this

-- Rational lengths 1/(n+1) suffice; the smallest permitted constant is one.
example (C : ℝ) : let L := range (fun n : ℕ => 1 / ((n : ℝ) + 1))
    (∀ f : ℝ → ℝ, Continuous f → (∀ l ∈ L, ∀ x, |∫ t in x..x+l, f t| ≤ l) →
      ∀ x, |f x| ≤ C) ↔ 1 ≤ C := by
  intro L
  have hp : ∀ l ∈ L, 0 < l := by rintro _ ⟨n, rfl⟩; positivity
  have hcl : 0 ∈ closure L := mem_closure_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n => mem_range_self n)
  rw [window_stability_iff hp, and_iff_right hcl]
