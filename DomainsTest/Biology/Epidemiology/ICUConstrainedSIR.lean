/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ICUConstrainedSIR

/-! Tests for the ICU-constrained SIR model with `β = 3`, `γ = 1`, `uMax = 1`, `i_M = 1/10`:
the thresholds are `σ₀ = 1/3 < σ_max = 1/2`; `Φ₀ < Φ_max` past `σ₀`; the state `(1/2, 1/10)`
is viable but not safe (without control the trajectory breaches `i_M`; under the maximal
control it does not); the state `(4/5, 1/10)`, which starts at the capacity, is not viable
(every admissible control breaches it later); a non-constant admissible control; the
uncontrolled epidemic crosses the herd-immunity threshold; uniqueness of trajectories. -/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.ICUConstrainedSIR

open Domains.Biology.Epidemiology.ICUConstrainedSIR

theorem threshold_zero_eq : threshold 3 1 0 = 1 / 3 := by norm_num [threshold]

theorem threshold_max_eq : threshold 3 1 1 = 1 / 2 := by norm_num [threshold]

/-- `σ₀ < σ_max`. -/
example : threshold 3 1 0 < threshold 3 1 1 := by
  rw [threshold_zero_eq, threshold_max_eq]; norm_num

/-- The general comparison agrees: `σ₀ < σ_max` for `0 < uMax < β`. -/
example : threshold 3 1 0 < threshold 3 1 1 := threshold_zero_lt one_pos one_pos (by norm_num)

/-- Edge convention: below the threshold, including `s ≤ 0`, the boundary is `i_M`. -/
example : boundary (1 / 3) (1 / 10) 0 = 1 / 10 ∧ boundary (1 / 3) (1 / 10) (1 / 4) = 1 / 10 :=
  ⟨boundary_of_lt (by norm_num), boundary_of_lt (by norm_num)⟩

/-- `Φ_max(1/2) = i_M`: the peak of the maximal-control boundary curve. -/
theorem phi_max_half : boundary (threshold 3 1 1) (1 / 10) (1 / 2) = 1 / 10 := by
  rw [threshold_max_eq]; exact boundary_self (by norm_num)

/-- `Φ₀(1/2) < i_M`, from `log (3/2) < 1/2`. -/
theorem phi_zero_half : boundary (threshold 3 1 0) (1 / 10) (1 / 2) < 1 / 10 := by
  rw [threshold_zero_eq, boundary_of_le (by norm_num),
    show (1 : ℝ) / 2 / (1 / 3) = 3 / 2 by norm_num]
  have := log_lt_sub_one_of_pos (x := 3 / 2) (by norm_num) (by norm_num)
  linarith

/-- `Φ₀(s) < Φ_max(s)` between the thresholds (`s = 1/2`) and past both (`s = 1`). -/
example : boundary (threshold 3 1 0) (1 / 10) (1 / 2) < boundary (threshold 3 1 1) (1 / 10) (1 / 2)
    ∧ boundary (threshold 3 1 0) (1 / 10) 1 < boundary (threshold 3 1 1) (1 / 10) 1 := by
  refine ⟨by rw [phi_max_half]; exact phi_zero_half, ?_⟩
  rw [threshold_zero_eq, threshold_max_eq]
  exact boundary_lt_boundary (by norm_num) (by norm_num) (by norm_num)

/-- `Φ_max(4/5) < i_M`, from `log (8/5) < 3/5`. -/
theorem phi_max_four_fifths : boundary (threshold 3 1 1) (1 / 10) (4 / 5) < 1 / 10 := by
  rw [threshold_max_eq, boundary_of_le (by norm_num),
    show (4 : ℝ) / 5 / (1 / 2) = 8 / 5 by norm_num]
  have := log_lt_sub_one_of_pos (x := 8 / 5) (by norm_num) (by norm_num)
  linarith

theorem half_mem_triangle : ((1 : ℝ) / 2, (1 : ℝ) / 10) ∈ triangle := by
  norm_num [triangle]

theorem four_fifths_mem_triangle : ((4 : ℝ) / 5, (1 : ℝ) / 10) ∈ triangle := by
  norm_num [triangle]

theorem isAdmissible_max : IsAdmissible 1 fun _ => (1 : ℝ) :=
  ⟨measurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩

theorem isAdmissible_zero : IsAdmissible 0 fun _ => (0 : ℝ) :=
  ⟨measurable_const, fun _ => le_rfl, fun _ => le_rfl⟩

/-- A non-constant admissible control: `u(t) = max 0 (min 1 t)`. -/
example : IsAdmissible 1 fun t => max 0 (min 1 t) :=
  ⟨(continuous_const.max (continuous_const.min continuous_id)).measurable,
    fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩

/-- `(1/2, 1/10)` is viable but not safe. -/
example : ((1 : ℝ) / 2, (1 : ℝ) / 10) ∈ viableSet 3 1 1 (1 / 10) \ safeSet 3 1 (1 / 10) := by
  rw [viableSet_eq one_pos zero_le_one (by norm_num), safeSet_eq (by norm_num) one_pos]
  refine ⟨⟨half_mem_triangle, by norm_num, phi_max_half.ge⟩, fun ⟨_, _, h⟩ => ?_⟩
  exact (not_le.2 phi_zero_half) h

/-- From `(1/2, 1/10)` the uncontrolled epidemic has a trajectory, and every such trajectory
breaches `i_M = 1/10`. -/
example : (∃ s i : ℝ → ℝ, IsSolution 3 1 (fun _ => 0) s i ∧ s 0 = 1 / 2 ∧ i 0 = 1 / 10) ∧
    ∀ s i : ℝ → ℝ, IsSolution 3 1 (fun _ => 0) s i → s 0 = 1 / 2 → i 0 = 1 / 10 →
      ∃ t, 0 ≤ t ∧ 1 / 10 < i t := by
  refine ⟨exists_isSolution_const zero_le_one 0 (by norm_num) (by norm_num),
    fun s i h hs hi => ?_⟩
  refine h.exists_lt_of_boundary_lt isAdmissible_zero (by norm_num) one_pos
    (by rw [hs, hi]; exact half_mem_triangle) ?_
  rw [hs, hi]
  exact phi_zero_half

/-- From `(1/2, 1/10)` the maximal control `u ≡ 1` has a trajectory, and every such trajectory
keeps `i ≤ 1/10`. -/
example : (∃ s i : ℝ → ℝ, IsSolution 3 1 (fun _ => 1) s i ∧ s 0 = 1 / 2 ∧ i 0 = 1 / 10) ∧
    ∀ s i : ℝ → ℝ, IsSolution 3 1 (fun _ => 1) s i → s 0 = 1 / 2 → i 0 = 1 / 10 →
      ∀ t, 0 ≤ t → i t ≤ 1 / 10 := by
  refine ⟨exists_isSolution_const zero_le_one 1 (by norm_num) (by norm_num),
    fun s i h hs hi t ht => ?_⟩
  refine h.le_of_le_boundary isAdmissible_max (by norm_num) one_pos (by rw [hs]; norm_num)
    (by rw [hi]; norm_num) (by norm_num) (fun _ => le_rfl) ?_ ht
  rw [hs, hi]
  exact phi_max_half.ge

/-- `(4/5, 1/10)` starts at the ICU capacity but is not viable: every admissible control with
`uMax = 1` breaches `i_M = 1/10` at some later time. -/
example : ((4 : ℝ) / 5, (1 : ℝ) / 10) ∉ viableSet 3 1 1 (1 / 10) ∧
    ∀ (u s i : ℝ → ℝ), IsAdmissible 1 u → IsSolution 3 1 u s i → s 0 = 4 / 5 →
      i 0 = 1 / 10 → ∃ t, 0 < t ∧ 1 / 10 < i t := by
  refine ⟨fun hx => ?_, fun u s i hu h hs hi => ?_⟩
  · rw [viableSet_eq one_pos zero_le_one (by norm_num)] at hx
    exact (not_le.2 phi_max_four_fifths) hx.2.2
  · obtain ⟨t, ht, hlt⟩ := h.exists_lt_of_boundary_lt hu (by norm_num) one_pos
      (by rw [hs, hi]; exact four_fifths_mem_triangle) (by rw [hs, hi]; exact phi_max_four_fifths)
    refine ⟨t, ht.lt_of_ne ?_, hlt⟩
    rintro rfl
    rw [hi] at hlt
    exact hlt.false

/-- The uncontrolled epidemic from `(1/2, 1/10)` ends below the herd-immunity threshold
`σ₀ = 1/3`, and the epidemic dies out. -/
example (s i : ℝ → ℝ) (h : IsSolution 3 1 (fun _ => 0) s i) (hs : s 0 = 1 / 2)
    (hi : i 0 = 1 / 10) : ∃ sInf, Tendsto s atTop (𝓝 sInf) ∧ Tendsto i atTop (𝓝 0) ∧
      0 < sInf ∧ sInf < 1 / 3 := by
  have hx : (s 0, i 0) ∈ triangle := by rw [hs, hi]; exact half_mem_triangle
  obtain ⟨-, sInf, hsl, hil, hpos, -, -⟩ := h.asymptotics isAdmissible_zero (by norm_num) one_pos hx
  have := h.limit_lt_threshold_zero isAdmissible_zero (by norm_num) one_pos hx
    (MeasureTheory.integrable_zero ℝ ℝ MeasureTheory.volume).integrableOn hsl
  rw [threshold_zero_eq] at this
  exact ⟨sInf, hsl, hil, hpos, this⟩

/-- Along the uncontrolled epidemic, the first integral of the maximal control does not
decrease while that of the uncontrolled flow is conserved. -/
example (s i : ℝ → ℝ) (h : IsSolution 3 1 (fun _ => 0) s i) (hs : s 0 = 1 / 2)
    (hi : i 0 = 1 / 10) {t : ℝ} (ht : 0 ≤ t) :
    firstIntegral (1 / 2) (1 / 2) (1 / 10) ≤ firstIntegral (1 / 2) (s t) (i t) ∧
      firstIntegral (1 / 3) (s t) (i t) = firstIntegral (1 / 3) (1 / 2) (1 / 10) := by
  have hs0 : 0 < s 0 := by rw [hs]; norm_num
  have hi0 : 0 ≤ i 0 := by rw [hi]; norm_num
  have hmono := h.monotoneOn_firstIntegral (uMax := 0) isAdmissible_zero hs0 hi0 zero_le_one
    (c := 1) (by norm_num) fun _ => zero_le_one
  have hcons := h.firstIntegral_eq_of_const le_rfl (by norm_num) hs0 ht
  rw [threshold_max_eq] at hmono
  rw [threshold_zero_eq, hs, hi] at hcons
  refine ⟨?_, hcons⟩
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [hs, hi] at this
  exact this

/-- Trajectories are determined by their initial values. -/
example (s i s' i' : ℝ → ℝ) (h : IsSolution 3 1 (fun _ => 1) s i)
    (h' : IsSolution 3 1 (fun _ => 1) s' i') (hs : s 0 = s' 0) (hi : i 0 = i' 0) :
    s 2 = s' 2 ∧ i 2 = i' 2 :=
  h.eq_of_initial isAdmissible_max h' hs hi (by norm_num)

end DomainsTest.Biology.Epidemiology.ICUConstrainedSIR
