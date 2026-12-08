/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousPostedPriceWeakLimit
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # A point mass rising to the price

One bidder whose value is the point `t`, with law `δ_t`. At a common price `p`, ties accepting,
the expected receipt is `p` if `p ≤ t` and `0` otherwise. As `t` rises to `2` from below, the
laws `δ_t` converge weakly to `δ_2`: the receipt at the fixed price `2` stays `0` and jumps to
`2` at the limit, while the receipts at prices `q < 2` recover it. A bound at the single price
`2`, or at every price `p ≥ 2`, therefore defines a set of points `t` that is not closed. A
bound at every price `p > c` gives the closed set `(-∞, max c B]` for `B ≥ 0` and the empty set
for `B < 0`, for every threshold `c`, including negative ones.
-/

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- The receipt of one bidder with value `t` at price `p`. -/
private lemma receipt_dirac (t p : ℝ) :
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) =
      if p ≤ t then p else 0 := by
  rw [expectedAnonymousRevenue_eq, Fin.prod_univ_one, measureReal_def]
  by_cases h : p ≤ t
  · have : t ∉ Iio p := fun h' => (not_lt.2 h) h'
    simp [h, this]
  · have : t ∈ Iio p := not_le.1 h
    simp [h, this]

/-- The family `t ↦ δ_t` as a parameterized bidder. -/
private lemma continuous_dirac_family :
    ∀ i : Fin 1, Continuous fun t : ℝ => (fun _ : Fin 1 => diracProba t) i :=
  fun _ => continuous_diracProba

/-- The feasible set for threshold `c` and bound `B`. -/
private lemma setOf_dirac_eq (c B : ℝ) :
    {t : ℝ | ∀ p > c,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ B} =
      if 0 ≤ B then Iic (max c B) else ∅ := by
  ext t
  simp only [receipt_dirac, mem_ofPred_eq]
  split_ifs with hB
  · simp only [mem_Iic]
    constructor
    · intro h
      by_contra ht
      push Not at ht
      have hc : c < t := lt_of_le_of_lt (le_max_left _ _) ht
      have := h t hc
      rw [ite_eq_left le_rfl] at this
      linarith [le_max_right c B]
    · intro ht p hp
      split_ifs with hpt
      · rcases le_total c B with h | h
        · rw [max_eq_right h] at ht
          linarith
        · rw [max_eq_left h] at ht
          linarith
      · exact hB
  · simp only [mem_empty_iff_false, iff_false, not_forall, not_le]
    refine ⟨max c t + 1, by linarith [le_max_left c t], ?_⟩
    rw [ite_eq_right (by linarith [le_max_right c t])]
    linarith

/-! ### The closed set at every price above a threshold -/

/-- Threshold `1`, bound `2`: the feasible points form `(-∞, 2]`, which contains the limit `2`. -/
example : {t : ℝ | ∀ p > 1,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ 2} =
      Iic 2 := by
  rw [setOf_dirac_eq, ite_eq_left (by norm_num), max_eq_right (by norm_num)]

/-- Threshold `3` above the bound `2`: the feasible points form `(-∞, 3]`. -/
example : {t : ℝ | ∀ p > 3,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ 2} =
      Iic 3 := by
  rw [setOf_dirac_eq, ite_eq_left (by norm_num), max_eq_left (by norm_num)]

/-- A negative threshold is allowed: with `c = -1` and `B = 0` the feasible points are `t ≤ 0`. -/
example : {t : ℝ | ∀ p > -1,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ 0} =
      Iic 0 := by
  rw [setOf_dirac_eq, ite_eq_left le_rfl, max_eq_right (by norm_num)]

/-- A negative bound is met by no law, since a positive price above `c` earns at least `0`. -/
example : {t : ℝ | ∀ p > 1,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ -1} =
      ∅ := by
  rw [setOf_dirac_eq, ite_eq_right (by norm_num)]

/-- The theorem applies to the family `t ↦ δ_t`. -/
example (c B : ℝ) : IsClosed {t : ℝ | ∀ p > c,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ B} :=
  isClosed_setOf_forall_integral_anonymousReceipt_le continuous_dirac_family c B

/-- **Compact parameters.** On `[0, 5]` the points meeting the bound `2` at every price above `1`
have a greatest element, and it is `2`. -/
example : IsGreatest (Icc (0 : ℝ) 5 ∩ {t : ℝ | ∀ p > 1,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ 2})
      2 := by
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := 5)).inter_right
    (isClosed_setOf_forall_integral_anonymousReceipt_le continuous_dirac_family 1 2)
  obtain ⟨x, hx⟩ := hK.exists_isGreatest ⟨0, ⟨by norm_num, by norm_num⟩, by
    rw [setOf_dirac_eq, ite_eq_left (by norm_num)]; simp⟩
  rw [setOf_dirac_eq, ite_eq_left (by norm_num), max_eq_right (by norm_num)] at hx ⊢
  have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 5 ∩ Iic 2 := ⟨⟨by norm_num, by norm_num⟩, le_rfl⟩
  exact ⟨h2, fun y hy => hy.2⟩

/-! ### The receipt at a fixed price jumps at the limit -/

/-- Below the price, the receipt at `2` is `0`. -/
example : Tendsto (fun t : ℝ =>
    ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)))
      (𝓝[<] 2) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < 2)
  rw [receipt_dirac, ite_eq_right (not_le.2 ht)]

/-- At the limit `δ_2` the tie sells, and the receipt at `2` is `2`. -/
example : ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => (diracProba (2 : ℝ) : Measure ℝ))
    = 2 := by
  rw [receipt_dirac, ite_eq_left le_rfl]

/-- At the limit, the receipts at prices `q < 2` recover the receipt `2` at the price `2`. -/
example : Tendsto (fun q : ℝ =>
    ∫ v, anonymousReceipt q v ∂Measure.pi (fun _ : Fin 1 => (diracProba (2 : ℝ) : Measure ℝ)))
      (𝓝[<] 2) (𝓝 2) := by
  refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : q < 2)
  rw [receipt_dirac, ite_eq_left hq.le, id]

/-- **Falsifier: one fixed price.** The points whose receipt at the price `2` is at most `0` form
the set `(-∞, 2)`, which is not closed. -/
example : ¬ IsClosed {t : ℝ |
    ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ 0} := by
  have he : {t : ℝ |
      ∫ v, anonymousReceipt 2 v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ 0} =
        Iio 2 := by
    ext t
    simp only [receipt_dirac, mem_ofPred_eq, mem_Iio]
    split_ifs with h <;> constructor <;> intro h' <;> linarith
  rw [he]
  intro hc
  have h2 : (2 : ℝ) ∈ closure (Iio 2) := by
    rw [closure_Iio]
    exact mem_Iic.2 le_rfl
  rw [hc.closure_eq] at h2
  exact lt_irrefl _ h2

/-- **Falsifier: a non-strict threshold.** With prices `p ≥ 2` instead of `p > 2`, the points
meeting the bound `0` form the set `(-∞, 2)`, which is not closed. With `p > 2` the same bound
gives `(-∞, 2]`. -/
example : ¬ IsClosed {t : ℝ | ∀ p ≥ 2,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ 0} := by
  have he : {t : ℝ | ∀ p ≥ 2,
      ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ 0} =
        Iio 2 := by
    ext t
    simp only [receipt_dirac, mem_ofPred_eq, mem_Iio]
    constructor
    · intro h
      by_contra ht
      push Not at ht
      have := h 2 le_rfl
      rw [ite_eq_left ht] at this
      linarith
    · intro ht p hp
      rw [ite_eq_right (by linarith)]
  rw [he]
  intro hc
  have h2 : (2 : ℝ) ∈ closure (Iio 2) := by
    rw [closure_Iio]
    exact mem_Iic.2 le_rfl
  rw [hc.closure_eq] at h2
  exact lt_irrefl _ h2

example : {t : ℝ | ∀ p > 2,
    ∫ v, anonymousReceipt p v ∂Measure.pi (fun _ : Fin 1 => (diracProba t : Measure ℝ)) ≤ 0} =
      Iic 2 := by
  rw [setOf_dirac_eq, ite_eq_left le_rfl, max_eq_left (by norm_num)]

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isClosed_setOf_forall_integral_anonymousReceipt_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isClosed_setOf_forall_integral_anonymousReceipt_le
