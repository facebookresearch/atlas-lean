/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# The first time a continuous function reaches a level

A real function `g` continuous on `[a, b]` with `g a < e ≤ g b` takes the value `e` on `[a, b]`
(the intermediate value theorem); among those times there is a first one, before which `g` stays
below `e`.

## Main results

* `ContinuousOn.exists_first_eq`: if `a ≤ b`, `g` is continuous on `[a, b]` and
  `g a < e ≤ g b`, some `s ∈ [a, b]` has `g s = e` and `g u < e` for every `u ∈ [a, s)`.
-/

@[expose] public section

open Set

/-- **First time a continuous function reaches a level.** Let `a ≤ b` and let `g : ℝ → ℝ` be
continuous on `[a, b]` with `g a < e ≤ g b`. Then some `s` with `a ≤ s ≤ b` has `g s = e`, and
`g u < e` for every `u` with `a ≤ u < s`.

Source: derived here. -/
theorem ContinuousOn.exists_first_eq {g : ℝ → ℝ} {a b e : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (ha : g a < e) (hb : e ≤ g b) :
    ∃ s ∈ Icc a b, g s = e ∧ ∀ u ∈ Ico a s, g u < e := by
  have hS : IsCompact (Icc a b ∩ g ⁻¹' {e}) :=
    isCompact_Icc.of_isClosed_subset (hg.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hab hg ⟨ha.le, hb⟩
  obtain ⟨s, hs, hmin⟩ := hS.exists_isLeast ⟨w, hw, hwe⟩
  refine ⟨s, hs.1, hs.2, fun u hu => lt_of_not_ge fun hge => ?_⟩
  have hub : u ≤ b := hu.2.le.trans hs.1.2
  obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hu.1 (hg.mono (Icc_subset_Icc_right hub))
    ⟨ha.le, hge⟩
  exact (hmin ⟨⟨hc.1, hc.2.trans hub⟩, hce⟩).not_gt (hc.2.trans_lt hu.2)
