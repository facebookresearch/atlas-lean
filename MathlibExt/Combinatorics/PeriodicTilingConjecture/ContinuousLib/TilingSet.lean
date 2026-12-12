/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Action

/-!
# Basic facts about continuous tiling sets

Elementary consequences of `IsContinuousTiling σ Λ`, used in Section 2 of R. Greenfeld and
T. Tao, *A counterexample to the periodic tiling conjecture*, Ann. of Math. 200 (2024): distinct
translates in a tiling meet in a null set, almost every point is covered, and a tiling set of a
bounded set of positive measure is countable.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.ContinuousLib

open Set Bornology MeasureTheory Metric
open scoped Pointwise
open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

variable {d : ℕ}

/-- Membership in a translate: `x ∈ v +ᵥ A` if and only if `x - v ∈ A`. -/
theorem mem_vadd_iff_sub_mem {v x : Fin d → ℝ} {A : Set (Fin d → ℝ)} :
    x ∈ v +ᵥ A ↔ x - v ∈ A := by
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]

/-- Lebesgue measure on `ℝ^d` is translation invariant. -/
theorem volume_vadd (v : Fin d → ℝ) (A : Set (Fin d → ℝ)) : volume (v +ᵥ A) = volume A :=
  measure_vadd _ _ _

/-- The measure of the intersection of two translates only depends on their difference. -/
theorem volume_vadd_inter_vadd (v w : Fin d → ℝ) (A B : Set (Fin d → ℝ)) :
    volume ((v +ᵥ A) ∩ (w +ᵥ B)) = volume (((v - w) +ᵥ A) ∩ B) := by
  have : (v +ᵥ A) ∩ (w +ᵥ B) = w +ᵥ (((v - w) +ᵥ A) ∩ B) := by
    rw [Set.vadd_set_inter, vadd_vadd, add_sub_cancel]
  rw [this, volume_vadd]

namespace IsContinuousTiling

variable {σ Λ : Set (Fin d → ℝ)}

/-- Almost every point is covered by some translate of a tile in a continuous tiling. -/
theorem ae_covered (h : IsContinuousTiling σ Λ) : ∀ᵐ x, ∃ v ∈ Λ, x ∈ v +ᵥ σ :=
  h.mono fun _ hx => hx.exists

/-- Two distinct translates of a continuous tiling meet in a null set. -/
theorem volume_inter_eq_zero (h : IsContinuousTiling σ Λ) {v w : Fin d → ℝ} (hv : v ∈ Λ)
    (hw : w ∈ Λ) (hvw : v ≠ w) : volume ((v +ᵥ σ) ∩ (w +ᵥ σ)) = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp h)
  rintro x ⟨hxv, hxw⟩ hx
  exact hvw (hx.unique ⟨hv, hxv⟩ ⟨hw, hxw⟩)

/-- A continuous tiling set of a bounded measurable set of positive measure meets every ball in
a finite set. -/
theorem finite_inter_closedBall (h : IsContinuousTiling σ Λ) (hb : IsBounded σ)
    (hm : MeasurableSet σ) (hpos : 0 < volume σ) (n : ℝ) :
    (Λ ∩ closedBall 0 n).Finite := by
  by_contra hinf
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have hfin : volume (closedBall (0 : Fin d → ℝ) (n + r)) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hpos.ne' hfin
  obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf N
  have hsub : (⋃ v ∈ S, v +ᵥ σ) ⊆ closedBall (0 : Fin d → ℝ) (n + r) := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨v, hvS, hxv⟩ := hx
    have hv := (hSsub hvS).2
    rw [mem_vadd_iff_sub_mem] at hxv
    have h1 := hr hxv
    rw [mem_closedBall_zero_iff] at h1 hv ⊢
    calc ‖x‖ = ‖v + (x - v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v‖ + ‖x - v‖ := norm_add_le _ _
      _ ≤ n + r := add_le_add hv h1
  have hvol : volume (⋃ v ∈ S, v +ᵥ σ) = N * volume σ := by
    rw [measure_biUnion_finset₀]
    · simp [hScard]
    · intro v hv w hw hvw
      exact volume_inter_eq_zero h (hSsub hv).1 (hSsub hw).1 hvw
    · intro v _
      exact (hm.const_vadd v).nullMeasurableSet
  have := measure_mono (μ := volume) hsub
  rw [hvol] at this
  exact absurd (lt_of_lt_of_le hN this) (lt_irrefl _)

/-- A continuous tiling set of a bounded measurable set of positive measure is countable. -/
theorem countable (h : IsContinuousTiling σ Λ) (hb : IsBounded σ) (hm : MeasurableSet σ)
    (hpos : 0 < volume σ) : Λ.Countable := by
  have : Λ = ⋃ n : ℕ, Λ ∩ closedBall 0 n := by
    ext v
    simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    refine ⟨fun hv => ?_, fun ⟨_, hv, _⟩ => hv⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖v‖
    exact ⟨n, hv, hn⟩
  rw [this]
  exact countable_iUnion fun n => (finite_inter_closedBall h hb hm hpos n).countable

/-- If a countable family of translates covers almost every point of a set of positive measure,
one of the translates meets that set in positive measure. -/
theorem exists_volume_inter_pos (h : IsContinuousTiling σ Λ) (hc : Λ.Countable)
    {B : Set (Fin d → ℝ)} (hB : volume B ≠ 0) : ∃ v ∈ Λ, volume ((v +ᵥ σ) ∩ B) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hB
  have hnull : volume (⋃ v ∈ Λ, (v +ᵥ σ) ∩ B) = 0 :=
    (measure_biUnion_null_iff hc).mpr hcon
  have hae := ae_covered h
  rw [ae_iff] at hae
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hnull hae)
  by_cases hcov : ∃ v ∈ Λ, x ∈ v +ᵥ σ
  · obtain ⟨v, hv, hxv⟩ := hcov
    exact Or.inl (mem_biUnion hv ⟨hxv, hx⟩)
  · exact Or.inr hcov

end IsContinuousTiling

end MathlibExt.Combinatorics.PeriodicTiling.ContinuousLib
