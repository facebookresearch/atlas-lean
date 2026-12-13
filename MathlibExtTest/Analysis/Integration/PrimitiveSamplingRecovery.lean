/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.PrimitiveSamplingRecovery
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.DerivedSet
import Mathlib.Tactic.NormNum

open Set Filter intervalIntegral
open scoped Topology ContDiff

-- Lebl's original rational samples: local continuity suffices and the endpoints are recovered.
example {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (h : ∀ q : ℚ, (q : ℝ) ∈ Icc a b → (∫ t in a..(q : ℝ), f t) = 0) :
    EqOn f (fun _ => 0) (Icc a b) := by
  let Q := range ((↑) : ℚ → ℝ)
  let S := Icc a b ∩ Q
  have hS : S ⊆ Icc a b := inter_subset_left
  have hQ : Dense Q := Rat.denseRange_cast
  have he : closure S = Icc a b := by
    refine Subset.antisymm (closure_minimal hS isClosed_Icc) ?_
    rw [← closure_Ioo hab.ne]; apply closure_minimal _ isClosed_closure
    intro x hx
    exact closure_mono (inter_subset_inter_left Q Ioo_subset_Icc_self)
      (isOpen_Ioo.inter_closure ⟨hx, hQ x⟩)
  apply (closure_eq_Icc_iff_primitive_samples_determine hab hS).mp he f _ hc continuousOn_const
  rintro x ⟨hx, q, rfl⟩; simpa using h q hx

-- The sample at 2 itself, even together with a whole remote interval of samples, cannot
-- determine f(2). All these primitive samples vanish while the integrand takes the value 7.
example : ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 2 = 7 ∧
    ∀ t ∈ insert (2 : ℝ) (Icc 0 1), (∫ y in (0 : ℝ)..t, f y) = 0 := by
  apply exists_smooth_zero_primitive_samples
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
  have hs : (insert (2 : ℝ) (Icc 0 1) \ {2}) ⊆ Icc 0 1 := by
    rintro x ⟨h, hn⟩; exact h.resolve_left hn
  exact fun hx => (by norm_num : ¬ (2 : ℝ) ≤ 1) ((closure_minimal hs isClosed_Icc) hx).2

-- In contrast, 1 is not sampled on the open interval (0,1), but accumulation there determines
-- the integrand's value at 1, even when the ambient interval extends beyond it.
example {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 2)) (hg : ContinuousOn g (Icc 0 2))
    (h : ∀ t ∈ Ioo 0 1, (∫ y in (0 : ℝ)..t, f y) = ∫ y in (0 : ℝ)..t, g y) : f 1 = g 1 := by
  have ha : (1 : ℝ) ∈ derivedSet (Icc 0 1) :=
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 1 (by norm_num [mem_Icc])).accPt
  rw [← closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), derivedSet_closure] at ha
  have hs : Ioo (0 : ℝ) 1 ⊆ Icc 0 2 := fun t ht => ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩
  exact (accPt_iff_primitive_samples_determine hs (by norm_num [mem_Icc])).mp ha f g hf hg h

-- Pointwise identifiability cannot hold for any finite set of samples, even at a sampled point.
example {s : Set ℝ} (hfin : s.Finite) (hs : s ⊆ Icc 0 1) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ¬ (∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      (∀ t ∈ s, (∫ y in (0 : ℝ)..t, f y) = ∫ y in (0 : ℝ)..t, g y) → f x = g x) := by
  intro he
  have ha := (accPt_iff_primitive_samples_determine hs hx).mpr he
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt,
    (hfin.subset (sdiff_subset : s \ {x} ⊆ s)).isClosed.closure_eq] at ha
  exact ha.2 rfl

-- The converse of full recovery forces approximation of even an unsampled interval endpoint.
example {s : Set ℝ} (hs : s ⊆ Icc 0 1)
    (h : ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
      (∀ t ∈ s, (∫ y in (0 : ℝ)..t, f y) = ∫ y in (0 : ℝ)..t, g y) → EqOn f g (Icc 0 1)) :
    (1 : ℝ) ∈ closure s := by
  rw [(closure_eq_Icc_iff_primitive_samples_determine zero_lt_one hs).mpr h]; norm_num [mem_Icc]
