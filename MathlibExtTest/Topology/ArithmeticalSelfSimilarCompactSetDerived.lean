/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.SetTheory.Ordinal.Topology
import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetDerived

namespace MetaMathlibExt.isSelfSimilarCompactSet_derivedSet_enum

open Ordinal

private theorem omega_le_endpoint : ω ≤ (ω ^ ω : Ordinal.{0}) := by
  calc
    ω = ω ^ (1 : Ordinal) := (opow_one _).symm
    _ ≤ ω ^ ω := opow_le_opow_right omega0_pos one_lt_omega0.le

variable {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ)
  {f g : Ordinal.{0} → ℝ}
  (hf : StrictAntiOn f (Set.Iic (ω ^ ω))) (hfK : f '' Set.Iic (ω ^ ω) = K)
  (hg : StrictAntiOn g (Set.Iic (ω ^ ω)))

-- The first point of the second derived set occurs at index ω².
example (hgK : g '' Set.Iic (ω ^ ω) = derivedSet^[2] K) :
    g 0 = f (ω ^ (2 : Ordinal)) := by
  simpa using isSelfSimilarCompactSet_derivedSet_enum hK (n := 2) (by decide) hf hfK hg hgK
    (α := 0) zero_le

-- At the first infinite index, adding one on the left fixes ω.
example (hgK : g '' Set.Iic (ω ^ ω) = derivedSet K) :
    g ω = f (ω * ω) := by
  simpa only [Nat.cast_one, opow_one, one_add_omega0] using
    isSelfSimilarCompactSet_derivedSet_enum hK (n := 1) le_rfl hf hfK hg
      (by simpa only [Function.iterate_one] using hgK) omega_le_endpoint

-- Every positive finite iterate retains the last point.
example {n : ℕ} (hn : 1 ≤ n) (hgK : g '' Set.Iic (ω ^ ω) = derivedSet^[n] K) :
    g (ω ^ ω) = f (ω ^ ω) := by
  simpa only [one_add_of_omega0_le omega_le_endpoint, ← opow_add, natCast_add_omega0] using
    isSelfSimilarCompactSet_derivedSet_enum hK hn hf hfK hg hgK (α := ω ^ ω) le_rfl

end MetaMathlibExt.isSelfSimilarCompactSet_derivedSet_enum

namespace MetaMathlibExt

open Ordinal Order Set

-- In the ordinal interval, 0, 1, and ω + 1 are isolated but ω is a limit point.
example :
    (0 : Ordinal.{0}) ∉ derivedSet (Iic (ω ^ ω)) ∧
    (1 : Ordinal.{0}) ∉ derivedSet (Iic (ω ^ ω)) ∧
    (ω + 1 : Ordinal.{0}) ∉ derivedSet (Iic (ω ^ ω)) ∧
    (ω : Ordinal.{0}) ∈ derivedSet (Iic (ω ^ ω)) := by
  have hω : (ω : Ordinal.{0}) ≤ ω ^ ω :=
    isSelfSimilarCompactSet_derivedSet_enum.omega_le_endpoint
  refine ⟨fun h => Ordinal.not_isSuccLimit_zero (mem_derivedSet.mp h).isSuccLimit, ?_, ?_, ?_⟩
  · intro h
    exact not_isSuccLimit_succ (0 : Ordinal.{0}) (by simpa only [succ_eq_add_one, zero_add] using
      (mem_derivedSet.mp h).isSuccLimit)
  · intro h
    exact not_isSuccLimit_succ ω (by simpa only [succ_eq_add_one] using
      (mem_derivedSet.mp h).isSuccLimit)
  · rw [mem_derivedSet, SuccOrder.accPt_principal]
    refine ⟨isSuccLimit_omega0.not_isMin, fun β hβ => ?_⟩
    exact ⟨succ β, (isSuccLimit_omega0.succ_lt hβ).le.trans hω,
      lt_succ β, isSuccLimit_omega0.succ_lt hβ⟩

-- The first infinite index skips the limit point, unlike the first two finite indices.
example {K : Set ℝ} {μ : ℕ} {ρ : ℝ} (hK : IsSelfSimilarCompactSet K μ ρ)
    {f t : Ordinal.{0} → ℝ}
    (hf : StrictAntiOn f (Iic (ω ^ ω))) (hfK : f '' Iic (ω ^ ω) = K)
    (ht : StrictAntiOn t (Iio (ω ^ ω))) (htK : t '' Iio (ω ^ ω) = selfSimilarLayer K 0) :
    t 0 = f 0 ∧ t 1 = f 1 ∧ t ω = f (ω + 1) := by
  have hω : (ω : Ordinal.{0}) < ω ^ ω := by
    calc
      ω = ω ^ (1 : Ordinal) := (opow_one _).symm
      _ < ω ^ ω := (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
  exact ⟨(isSelfSimilarCompactSet_layer_zero_enum hK hf hfK ht htK
      (omega0_pos.trans hω)).1 omega0_pos,
    (isSelfSimilarCompactSet_layer_zero_enum hK hf hfK ht htK
      (one_lt_omega0.trans hω)).1 one_lt_omega0,
    (isSelfSimilarCompactSet_layer_zero_enum hK hf hfK ht htK hω).2 le_rfl⟩

end MetaMathlibExt
