/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PreisachVaccinationSIR
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Tests for the SIR model with Preisach vaccination. Relays with thresholds `(1/4, 3/4)`: a
tent input `1 - |t - 1|` keeps the relay on after falling back to `1/2`; the input `|t - 1|`
keeps it off after rising back to `1/2`; inputs that touch `1/4` or `3/4` exactly switch it;
an input between the thresholds returns the initial state (here `7`); low and high input values
at negative times are ignored. Compatibility at and between the thresholds; membership in the
Preisach plane and in the phase domain. The Preisach output for a density `6` on
`[0, 1/4] × [1/2, 1]` and `1` on `[2, 3]²` is `vNat + 3/4` on the constant input `4` and `vNat`
on the input `0`. With `β = 15`, `γ = 1`, `μ = 3`, `vNat = 1/2`, `q = 2` (`qMax = 3`): `δ = 4`,
`R₀ = 45/14`, and the state switching on exactly the relays with `α₂ ≤ 1/2` has rate `3/4` and
gives the endemic equilibrium `(1/2, 4/15)`, a constant solution; `(1/3, ·)` and `(31/60, 0)`
are not endemic equilibria; the constant `(1/2, 1/2)`, the infection-free constant, and the
constant `(1/2, 4/15)` with an incompatible state are not solutions, while that equilibrium set to
`0` at negative times is one. With `R₀ = 1` (`β = 4`, `γ = μ = vNat = 1`), `(0, 0)` is not an
endemic equilibrium; `vNat = 0` with `q = qMax = 2` is admissible. The Lyapunov function with
`v = id`, `I* = 1/2`, `S* = 3`, `β = 4` takes the value `57/8 - (29/8) log 2` at `(1, 6)`. -/

@[expose] public section

open Real Set Filter MeasureTheory

namespace DomainsTest.Biology.Epidemiology.PreisachVaccinationSIR

open Domains.Biology.Epidemiology.PreisachVaccinationSIR

/-- A tent input that rises to `1` and falls back to `1/2` leaves the relay on. -/
theorem relay_tent : relay (fun t => 1 - |t - 1|) ((1 : ℝ) / 4, 3 / 4) 0 (3 / 2) = 1 := by
  have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) (3 / 2), 1 - |s - 1| ≤ (1 : ℝ) / 4 ∧
      ∀ τ ∈ Ioc s (3 / 2), 1 - |τ - 1| < (3 : ℝ) / 4 := by
    rintro ⟨s, hs, h1, h2⟩
    have hs1 : s < 1 := by
      by_contra h
      push Not at h
      rw [abs_of_nonneg (by linarith)] at h1
      linarith [hs.2]
    have := h2 1 ⟨hs1, by norm_num⟩
    norm_num at this
  have hon : ∃ s ∈ Icc (0 : ℝ) (3 / 2), (3 : ℝ) / 4 ≤ 1 - |s - 1| ∧
      ∀ τ ∈ Ioc s (3 / 2), (1 : ℝ) / 4 < 1 - |τ - 1| := by
    refine ⟨1, ⟨by norm_num, by norm_num⟩, by norm_num, fun τ hτ => ?_⟩
    rw [abs_of_pos (by linarith [hτ.1])]
    linarith [hτ.2]
  simp only [relay, hoff, hon, ↓reduceIte]

/-- The input `|t - 1|` falls to `0` and rises back to `1/2`: the relay stays off. -/
theorem relay_valley : relay (fun t => |t - 1|) ((1 : ℝ) / 4, 3 / 4) 1 (3 / 2) = 0 := by
  have hoff : ∃ s ∈ Icc (0 : ℝ) (3 / 2), |s - 1| ≤ (1 : ℝ) / 4 ∧
      ∀ τ ∈ Ioc s (3 / 2), |τ - 1| < (3 : ℝ) / 4 := by
    refine ⟨1, ⟨by norm_num, by norm_num⟩, by norm_num, fun τ hτ => ?_⟩
    rw [abs_of_pos (by linarith [hτ.1])]
    linarith [hτ.2]
  simp only [relay, hoff, ↓reduceIte]

/-- Touching the lower threshold `1/4` exactly switches the relay off. -/
theorem relay_touch_lower :
    relay (fun t => |t - 3 / 4| + 1 / 4) ((1 : ℝ) / 4, 3 / 4) 1 1 = 0 := by
  have hoff : ∃ s ∈ Icc (0 : ℝ) 1, |s - 3 / 4| + 1 / 4 ≤ (1 : ℝ) / 4 ∧
      ∀ τ ∈ Ioc s 1, |τ - 3 / 4| + 1 / 4 < (3 : ℝ) / 4 := by
    refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num, fun τ hτ => ?_⟩
    rw [abs_of_pos (by linarith [hτ.1])]
    linarith [hτ.2]
  simp only [relay, hoff, ↓reduceIte]

/-- Touching the upper threshold `3/4` exactly switches the relay on. -/
theorem relay_touch_upper :
    relay (fun t => 3 / 4 - |t - 3 / 4|) ((1 : ℝ) / 4, 3 / 4) 0 1 = 1 := by
  have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) 1, 3 / 4 - |s - 3 / 4| ≤ (1 : ℝ) / 4 ∧
      ∀ τ ∈ Ioc s 1, 3 / 4 - |τ - 3 / 4| < (3 : ℝ) / 4 := by
    rintro ⟨s, hs, h1, h2⟩
    have hs1 : s < 3 / 4 := by
      by_contra h
      push Not at h
      rw [abs_of_nonneg (by linarith)] at h1
      linarith [hs.2]
    have := h2 (3 / 4) ⟨hs1, by norm_num⟩
    norm_num at this
  have hon : ∃ s ∈ Icc (0 : ℝ) 1, (3 : ℝ) / 4 ≤ 3 / 4 - |s - 3 / 4| ∧
      ∀ τ ∈ Ioc s 1, (1 : ℝ) / 4 < 3 / 4 - |τ - 3 / 4| := by
    refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, by norm_num, fun τ hτ => ?_⟩
    rw [abs_of_pos (by linarith [hτ.1])]
    linarith [hτ.2]
  simp only [relay, hoff, hon, ↓reduceIte]

/-- Between the thresholds the relay keeps its initial state, whatever its value. -/
theorem relay_between : relay (fun _ => (1 : ℝ) / 2) ((1 : ℝ) / 4, 3 / 4) 7 1 = 7 := by
  have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) 1, (1 : ℝ) / 2 ≤ 1 / 4 ∧ ∀ τ ∈ Ioc s 1, (1 : ℝ) / 2 < 3 / 4 := by
    rintro ⟨s, -, h1, -⟩; norm_num at h1
  have hon : ¬ ∃ s ∈ Icc (0 : ℝ) 1, (3 : ℝ) / 4 ≤ 1 / 2 ∧ ∀ τ ∈ Ioc s 1, (1 : ℝ) / 4 < 1 / 2 := by
    rintro ⟨s, -, h1, -⟩; norm_num at h1
  simp only [relay, hoff, hon, ↓reduceIte]

/-- Input values at negative times do not enter the relay. -/
theorem relay_ignores_past :
    relay (fun t => if t < 0 then 0 else 1 / 2) ((1 : ℝ) / 4, 3 / 4) 1 1 = 1 := by
  have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) 1, (if s < 0 then (0 : ℝ) else 1 / 2) ≤ 1 / 4 ∧
      ∀ τ ∈ Ioc s 1, (if τ < 0 then (0 : ℝ) else 1 / 2) < 3 / 4 := by
    rintro ⟨s, hs, h1, -⟩
    simp only [not_lt.2 hs.1, ↓reduceIte] at h1; norm_num at h1
  have hon : ¬ ∃ s ∈ Icc (0 : ℝ) 1, (3 : ℝ) / 4 ≤ (if s < 0 then (0 : ℝ) else 1 / 2) ∧
      ∀ τ ∈ Ioc s 1, (1 : ℝ) / 4 < (if τ < 0 then (0 : ℝ) else 1 / 2) := by
    rintro ⟨s, hs, h1, -⟩
    simp only [not_lt.2 hs.1, ↓reduceIte] at h1; norm_num at h1
  simp only [relay, hoff, hon, ↓reduceIte]


/-- A high input value at a negative time does not switch the relay on. -/
theorem relay_ignores_high_past :
    relay (fun t => if t < 0 then 1 else 1 / 2) ((1 : ℝ) / 4, 3 / 4) 0 1 = 0 := by
  have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) 1, (if s < 0 then (1 : ℝ) else 1 / 2) ≤ 1 / 4 ∧
      ∀ τ ∈ Ioc s 1, (if τ < 0 then (1 : ℝ) else 1 / 2) < 3 / 4 := by
    rintro ⟨s, hs, h1, -⟩
    simp only [not_lt.2 hs.1, ↓reduceIte] at h1; norm_num at h1
  have hon : ¬ ∃ s ∈ Icc (0 : ℝ) 1, (3 : ℝ) / 4 ≤ (if s < 0 then (1 : ℝ) else 1 / 2) ∧
      ∀ τ ∈ Ioc s 1, (1 : ℝ) / 4 < (if τ < 0 then (1 : ℝ) else 1 / 2) := by
    rintro ⟨s, hs, h1, -⟩
    simp only [not_lt.2 hs.1, ↓reduceIte] at h1; norm_num at h1
  simp only [relay, hoff, hon, ↓reduceIte]

/-- Compatibility: between the thresholds both binary states are allowed. -/
example :
    IsCompatible (1 / 2) ((1 : ℝ) / 4, 3 / 4) 0 ∧ IsCompatible (1 / 2) ((1 : ℝ) / 4, 3 / 4) 1 :=
  ⟨⟨Or.inl rfl, fun h => by norm_num at h, fun h => by norm_num at h⟩,
    ⟨Or.inr rfl, fun h => by norm_num at h, fun h => by norm_num at h⟩⟩

/-- Compatibility at the lower threshold forces the state `0`. -/
example : ¬ IsCompatible (1 / 4) ((1 : ℝ) / 4, 3 / 4) 1 := fun h => by
  have := h.2.1 (by norm_num); norm_num at this

/-- Compatibility at the upper threshold forces the state `1`. -/
example : ¬ IsCompatible (3 / 4) ((1 : ℝ) / 4, 3 / 4) 0 := fun h => by
  have := h.2.2 (by norm_num); norm_num at this

/-- A compatible state is binary. -/
example : ¬ IsCompatible (1 / 2) ((1 : ℝ) / 4, 3 / 4) (1 / 2) := fun h => by
  rcases h.1 with h | h <;> norm_num at h

/-- The Preisach plane contains `(0, 1)` and no point with `α₁ = α₂`, `α₁ < 0` or `α₂ > 1`. -/
example : ((0 : ℝ), (1 : ℝ)) ∈ plane ∧ ((1 : ℝ) / 4, (1 : ℝ) / 4) ∉ plane ∧
    ((-1 : ℝ) / 4, (1 : ℝ) / 2) ∉ plane ∧ ((1 : ℝ) / 2, (3 : ℝ) / 2) ∉ plane := by
  refine ⟨⟨le_rfl, by norm_num, le_rfl⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact lt_irrefl _ h.2.1
  · have := h.1; norm_num at this
  · have := h.2.2; norm_num at this

/-- The phase domain contains its edge `S + I = 1` and excludes `I = 0`, `S = 0`, `S + I > 1`. -/
example : ((1 : ℝ) / 4, (3 : ℝ) / 4) ∈ domain ∧ ((0 : ℝ), (1 : ℝ) / 2) ∉ domain ∧
    ((1 : ℝ) / 2, (0 : ℝ)) ∉ domain ∧ ((2 : ℝ) / 3, (2 : ℝ) / 3) ∉ domain := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact lt_irrefl _ h.1
  · exact lt_irrefl _ h.2.1
  · have := h.2.2; norm_num at this

/-- The rectangle `[0, 1/4] × [1/2, 1]` of the Preisach plane. -/
noncomputable def rect : Set (ℝ × ℝ) := Icc (0 : ℝ) (1 / 4) ×ˢ Icc (1 / 2 : ℝ) 1

open Classical in
/-- A density with weight `6` on `rect` and `1` on `[2, 3]²`, outside the Preisach plane. -/
noncomputable def qRect (α : ℝ × ℝ) : ℝ :=
  if α ∈ rect then 6 else if α ∈ Icc (2 : ℝ) 3 ×ˢ Icc (2 : ℝ) 3 then 1 else 0

theorem measurableSet_rect : MeasurableSet rect := measurableSet_Icc.prod measurableSet_Icc

theorem volume_real_rect : volume.real rect = 1 / 8 := by
  rw [measureReal_def, rect, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- On the constant input `4` every relay of the plane is on, and the output is `vNat + 3/4`. -/
theorem preisach_rect_four : preisach qRect (1 / 3) (fun _ => 0) (fun _ => 4) 1 = 13 / 12 := by
  have h : ∀ α ∈ plane, qRect α * relay (fun _ => (4 : ℝ)) α ((fun _ => (0 : ℝ)) α) 1 =
      rect.indicator (fun _ => (6 : ℝ)) α := by
    intro α hα
    have hon : ∃ s ∈ Icc (0 : ℝ) 1, α.2 ≤ 4 ∧ ∀ τ ∈ Ioc s 1, α.1 < 4 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith [hα.2.2], fun _ _ => by linarith [hα.2.1, hα.2.2]⟩
    have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) 1, (4 : ℝ) ≤ α.1 ∧ ∀ τ ∈ Ioc s 1, (4 : ℝ) < α.2 := by
      rintro ⟨s, -, h1, -⟩; linarith [hα.2.1, hα.2.2]
    have hout : α ∉ Icc (2 : ℝ) 3 ×ˢ Icc (2 : ℝ) 3 := fun h => by linarith [h.2.1, hα.2.2]
    simp only [relay, hoff, hon, ↓reduceIte, mul_one, qRect, hout, Set.indicator]
  rw [preisach, setIntegral_congr_fun measurableSet_plane h,
    setIntegral_indicator measurableSet_rect, setIntegral_const,
    show plane ∩ rect = rect from Set.inter_eq_right.2 fun α hα =>
      ⟨hα.1.1, by linarith [hα.1.2, hα.2.1], hα.2.2⟩, volume_real_rect]
  norm_num

/-- On the constant input `0` every relay of the plane is off, whatever its initial state. -/
theorem preisach_rect_zero : preisach qRect (1 / 3) (fun _ => 1) (fun _ => 0) 1 = 1 / 3 := by
  have h : ∀ α ∈ plane, qRect α * relay (fun _ => (0 : ℝ)) α ((fun _ => (1 : ℝ)) α) 1 =
      (0 : ℝ) := by
    intro α hα
    have hoff : ∃ s ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ α.1 ∧ ∀ τ ∈ Ioc s 1, (0 : ℝ) < α.2 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, hα.1, fun _ _ => by linarith [hα.1, hα.2.1]⟩
    simp only [relay, hoff, ↓reduceIte, mul_zero]
  rw [preisach, setIntegral_congr_fun measurableSet_plane h, integral_zero, add_zero]


/-- The triangle `{0 ≤ α₁ < α₂ ≤ c}` of the plane has area `c² / 2`. -/
theorem volume_plane_inter_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    volume (plane ∩ {α : ℝ × ℝ | α.2 ≤ c}) = ENNReal.ofReal (c ^ 2 / 2) := by
  have hRB : volume (regionBetween (fun x : ℝ => x) (fun _ => c) (Ioc 0 c)) =
      ENNReal.ofReal (c ^ 2 / 2) := by
    rw [Measure.volume_eq_prod,
      volume_regionBetween_eq_integral (f := fun x : ℝ => x) (g := fun _ => c)
      (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc
      (fun x hx => hx.2)]
    congr 1
    rw [← intervalIntegral.integral_of_le hc]
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id]
    simp
    ring
  have hsub1 : regionBetween (fun x : ℝ => x) (fun _ => c) (Ioc 0 c) ⊆
      plane ∩ {α : ℝ × ℝ | α.2 ≤ c} := fun α hα =>
    ⟨⟨hα.1.1.le, hα.2.1, by linarith [hα.2.2]⟩, hα.2.2.le⟩
  have hsub2 : plane ∩ {α : ℝ × ℝ | α.2 ≤ c} ⊆
      regionBetween (fun x : ℝ => x) (fun _ => c) (Ioc 0 c) ∪
        (({0} : Set ℝ) ×ˢ (univ : Set ℝ) ∪ (univ : Set ℝ) ×ˢ {c}) := by
    intro α hα
    rcases hα.1.1.lt_or_eq with h1 | h1
    · rcases (show α.2 ≤ c from hα.2).lt_or_eq with h2 | h2
      · exact Or.inl ⟨⟨h1, by linarith [hα.1.2.1]⟩, hα.1.2.1, h2⟩
      · exact Or.inr (Or.inr ⟨trivial, h2⟩)
    · exact Or.inr (Or.inl ⟨h1.symm, trivial⟩)
  have hnull : volume (({0} : Set ℝ) ×ˢ (univ : Set ℝ) ∪ (univ : Set ℝ) ×ˢ {c}) = 0 := by
    refine measure_union_null ?_ ?_ <;>
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton] <;> simp
  refine le_antisymm ?_ (hRB ▸ measure_mono hsub1)
  calc volume (plane ∩ {α : ℝ × ℝ | α.2 ≤ c})
      ≤ volume (regionBetween (fun x : ℝ => x) (fun _ => c) (Ioc 0 c) ∪
          (({0} : Set ℝ) ×ˢ (univ : Set ℝ) ∪ (univ : Set ℝ) ×ˢ {c})) :=
        measure_mono hsub2
    _ ≤ volume (regionBetween (fun x : ℝ => x) (fun _ => c) (Ioc 0 c)) +
          volume (({0} : Set ℝ) ×ˢ (univ : Set ℝ) ∪ (univ : Set ℝ) ×ˢ {c}) :=
        measure_union_le _ _
    _ = ENNReal.ofReal (c ^ 2 / 2) := by rw [hnull, add_zero, hRB]

/-- The relay state switching on exactly the relays with `α₂ ≤ c`. -/
noncomputable def upState (c : ℝ) (α : ℝ × ℝ) : ℝ := if α.2 ≤ c then 1 else 0

theorem integral_upState {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ α in plane, (fun _ => (2 : ℝ)) α * upState c α = c ^ 2 := by
  have : (fun α => (fun _ => (2 : ℝ)) α * upState c α) =
      {α : ℝ × ℝ | α.2 ≤ c}.indicator fun _ => 2 := by
    funext α
    by_cases h : α.2 ≤ c <;> simp [upState, Set.indicator, h]
  rw [this, setIntegral_indicator (measurableSet_le measurable_snd measurable_const),
    setIntegral_const, measureReal_def, volume_plane_inter_le hc hc1,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

/-- Parameters `β = 15`, `γ = 1`, `μ = 3`, `vNat = 1/2`, `q = 2`, `qMax = 3`. -/
noncomputable def P₁ : Params where
  β := 15
  γ := 1
  μ := 3
  vNat := 1 / 2
  q := fun _ => 2
  qMax := 3
  β_pos := by norm_num
  γ_pos := by norm_num
  μ_pos := by norm_num
  vNat_nonneg := by norm_num
  measurable_q := measurable_const
  q_pos := fun _ _ => by norm_num
  q_le := fun _ _ => by norm_num

/-- Parameters with `R₀ = 1`: `β = 4`, `γ = μ = vNat = 1`, `q = 2`, `qMax = 3`. -/
noncomputable def P₂ : Params where
  β := 4
  γ := 1
  μ := 1
  vNat := 1
  q := fun _ => 2
  qMax := 3
  β_pos := by norm_num
  γ_pos := by norm_num
  μ_pos := by norm_num
  vNat_nonneg := by norm_num
  measurable_q := measurable_const
  q_pos := fun _ _ => by norm_num
  q_le := fun _ _ => by norm_num

example : P₁.δ = 4 := by norm_num [Params.δ, P₁]

example : P₁.R0 = 45 / 14 := by norm_num [Params.R0, Params.δ, P₁]

example : P₂.R0 = 1 := by norm_num [Params.R0, Params.δ, P₂]

theorem stateRate_upState_half : stateRate P₁ (upState (1 / 2)) = 3 / 4 := by
  rw [stateRate, show P₁.q = fun _ => 2 from rfl, integral_upState (by norm_num) (by norm_num)]
  norm_num [P₁]

theorem stateRate_upState_third : stateRate P₁ (upState (1 / 3)) = 11 / 18 := by
  rw [stateRate, show P₁.q = fun _ => 2 from rfl, integral_upState (by norm_num) (by norm_num)]
  norm_num [P₁]

theorem isInitialState_upState (c : ℝ) : IsInitialState (upState c) c := by
  refine ⟨(Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const
    measurable_const).aemeasurable, fun α hα => ⟨?_, fun h => ?_, fun h => by simp [upState, h]⟩⟩
  · by_cases h : α.2 ≤ c <;> simp [upState, h]
  · simp [upState, not_le.2 (show c < α.2 by linarith [hα.2.1])]

/-- `(1/2, upState (1/2))` is an endemic equilibrium for `P₁`. -/
theorem isEndemicEquilibrium_half : IsEndemicEquilibrium P₁ (1 / 2) (upState (1 / 2)) := by
  refine ⟨isInitialState_upState _, by norm_num, ?_⟩
  rw [stateRate_upState_half]
  norm_num [P₁, Params.δ]

/-- The equation fails at `x = 1/3`. -/
example : ¬ IsEndemicEquilibrium P₁ (1 / 3) (upState (1 / 3)) := fun h => by
  have := h.2.2
  rw [stateRate_upState_third] at this
  norm_num [P₁, Params.δ] at this

/-- The all-off state satisfies the equation at `x = 31/60` but is not compatible with it. -/
example : ¬ IsEndemicEquilibrium P₁ (31 / 60) (fun _ => 0) := fun h => by
  have := (h.1.2 ((1 : ℝ) / 10, 1 / 5) ⟨by norm_num, by norm_num, by norm_num⟩).2.2 (by norm_num)
  norm_num at this

/-- With `R₀ = 1`, the pair `(0, 0)` is compatible and satisfies the equation, but is not
endemic since `x = 0`. -/
example : ¬ IsEndemicEquilibrium P₂ 0 (fun _ => 0) := fun h => lt_irrefl _ h.2.1

/-- On the constant input `1/2` the state `upState (1/2)` is kept, so the output is `3/4`. -/
theorem preisach_const_half {t : ℝ} (ht : 0 ≤ t) :
    preisach P₁.q P₁.vNat (upState (1 / 2)) (fun _ => 1 / 2) t = 3 / 4 := by
  have h : ∀ α ∈ plane, P₁.q α * relay (fun _ => (1 : ℝ) / 2) α (upState (1 / 2) α) t =
      (fun _ => (2 : ℝ)) α * upState (1 / 2) α := by
    intro α hα
    have hq : P₁.q α = 2 := rfl
    rw [hq]
    congr 1
    by_cases h2 : α.2 ≤ 1 / 2
    · have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) t, (1 : ℝ) / 2 ≤ α.1 ∧ ∀ τ ∈ Ioc s t, (1 : ℝ) / 2 < α.2 := by
        rintro ⟨s, -, h1, -⟩; linarith [hα.2.1]
      simp only [relay, hoff, ↓reduceIte, upState, h2, ite_self]
    · by_cases h1 : (1 : ℝ) / 2 ≤ α.1
      · have hoff : ∃ s ∈ Icc (0 : ℝ) t, (1 : ℝ) / 2 ≤ α.1 ∧ ∀ τ ∈ Ioc s t, (1 : ℝ) / 2 < α.2 :=
          ⟨0, ⟨le_rfl, ht⟩, h1, fun _ _ => not_le.1 h2⟩
        simp only [relay, hoff, ↓reduceIte, upState, h2]
      · have hoff : ¬ ∃ s ∈ Icc (0 : ℝ) t, (1 : ℝ) / 2 ≤ α.1 ∧
            ∀ τ ∈ Ioc s t, (1 : ℝ) / 2 < α.2 := by
          rintro ⟨s, -, h, -⟩; exact h1 h
        have hon : ¬ ∃ s ∈ Icc (0 : ℝ) t, α.2 ≤ (1 : ℝ) / 2 ∧
            ∀ τ ∈ Ioc s t, α.1 < (1 : ℝ) / 2 := by
          rintro ⟨s, -, h, -⟩; exact h2 h
        simp only [relay, hoff, hon, ↓reduceIte]
  rw [preisach, setIntegral_congr_fun measurableSet_plane h,
    integral_upState (by norm_num) (by norm_num)]
  norm_num [P₁]

/-- The endemic equilibrium `(1/2, 4/15)` with state `upState (1/2)` is a constant solution. -/
theorem isSolution_half :
    IsSolution P₁ (upState (1 / 2)) (fun _ => 1 / 2) (fun _ => 4 / 15) := by
  refine ⟨isInitialState_upState _, ⟨by norm_num, by norm_num, by norm_num⟩, fun t _ => ?_,
    fun t ht => ?_⟩
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_
    norm_num [P₁, Params.δ]
  · refine (hasDerivWithinAt_const t _ _).congr_deriv ?_
    rw [preisach_const_half ht]
    norm_num [P₁]

/-- The constant `(1/2, 1/2)` is not a solution: the equation for `I` fails. -/
example : ¬ IsSolution P₁ (upState (1 / 2)) (fun _ => 1 / 2) (fun _ => 1 / 2) := fun h => by
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 := uniqueDiffOn_Ici 0 0 (Set.mem_Ici.2 le_rfl)
  have := hu.eq_deriv _ (h.hasDerivWithinAt_I 0 le_rfl) (hasDerivWithinAt_const 0 _ _)
  norm_num [P₁, Params.δ] at this

/-- The infection-free constant is not a solution: its initial point is not in `D`. -/
example : ¬ IsSolution P₁ (fun _ => 0) (fun _ => 0) (fun _ => 6 / 7) := fun h =>
  lt_irrefl _ h.mem_domain.1

/-- The state `upState (1/2)` changed at the single relay `(1/10, 1/5)` is not compatible with
the input value `1/2`, so the constant densities `(1/2, 4/15)` with it are not a solution. -/
example : ¬ IsSolution P₁ (Function.update (upState (1 / 2)) ((1 : ℝ) / 10, 1 / 5) 0)
    (fun _ => 1 / 2) (fun _ => 4 / 15) := fun h => by
  have := (h.initialState.2 ((1 : ℝ) / 10, 1 / 5) ⟨by norm_num, by norm_num, by norm_num⟩).2.2
    (by norm_num)
  simp at this

/-- Parameters on the boundary of the admissible set: no base vaccination (`vNat = 0`) and a
density that attains its bound (`q = qMax = 2`). -/
noncomputable def P₃ : Params where
  β := 15
  γ := 1
  μ := 3
  vNat := 0
  q := fun _ => 2
  qMax := 2
  β_pos := by norm_num
  γ_pos := by norm_num
  μ_pos := by norm_num
  vNat_nonneg := le_rfl
  measurable_q := measurable_const
  q_pos := fun _ _ => by norm_num
  q_le := fun _ _ => le_rfl

/-- With `vNat = 0` the infection-free equilibrium has `S = 1`, and `R₀ = 15/4`. -/
example : P₃.μ / (P₃.μ + P₃.vNat) = 1 ∧ P₃.R0 = 15 / 4 := by
  norm_num [Params.R0, Params.δ, P₃]

/-- The relay reads its input at nonnegative times only. -/
theorem relay_congr {I J : ℝ → ℝ} {α : ℝ × ℝ} {ν₀ t : ℝ} (h : ∀ s, 0 ≤ s → I s = J s) :
    relay I α ν₀ t = relay J α ν₀ t := by
  have h1 : (∃ s ∈ Icc 0 t, I s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, I τ < α.2) ↔
      ∃ s ∈ Icc 0 t, J s ≤ α.1 ∧ ∀ τ ∈ Ioc s t, J τ < α.2 := by
    refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [h s hs.1]
    exact and_congr_right fun _ => forall₂_congr fun τ hτ => by rw [h τ (hs.1.trans hτ.1.le)]
  have h2 : (∃ s ∈ Icc 0 t, α.2 ≤ I s ∧ ∀ τ ∈ Ioc s t, α.1 < I τ) ↔
      ∃ s ∈ Icc 0 t, α.2 ≤ J s ∧ ∀ τ ∈ Ioc s t, α.1 < J τ := by
    refine exists_congr fun s => and_congr_right fun hs => ?_
    rw [h s hs.1]
    exact and_congr_right fun _ => forall₂_congr fun τ hτ => by rw [h τ (hs.1.trans hτ.1.le)]
  classical
  unfold relay
  exact if_congr h1 rfl (if_congr h2 rfl rfl)

/-- Solutions see `t ≥ 0` only: the endemic equilibrium `(1/2, 4/15)` of `P₁`, set to `0` at
negative times, is still a solution, since its derivatives are taken within `[0, ∞)`. -/
example : IsSolution P₁ (upState (1 / 2)) (fun t => if t < 0 then 0 else 1 / 2)
    (fun t => if t < 0 then 0 else 4 / 15) := by
  have hI : ∀ t : ℝ, 0 ≤ t → (if t < 0 then (0 : ℝ) else 1 / 2) = 1 / 2 :=
    fun t ht => by simp only [not_lt.2 ht, ↓reduceIte]
  have hS : ∀ t : ℝ, 0 ≤ t → (if t < 0 then (0 : ℝ) else 4 / 15) = 4 / 15 :=
    fun t ht => by simp only [not_lt.2 ht, ↓reduceIte]
  have hrate : ∀ t : ℝ, 0 ≤ t → preisach P₁.q P₁.vNat (upState (1 / 2))
      (fun t => if t < 0 then 0 else 1 / 2) t = 3 / 4 := fun t ht => by
    rw [← preisach_const_half ht, preisach, preisach]
    congr 1
    refine setIntegral_congr_fun measurableSet_plane fun α _ => ?_
    rw [relay_congr hI]
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · simpa only [lt_irrefl, ↓reduceIte] using isInitialState_upState (1 / 2)
  · simp only [lt_irrefl, ↓reduceIte]
    exact ⟨by norm_num, by norm_num, by norm_num⟩
  · refine ((hasDerivWithinAt_const t (Ici 0) (1 / 2 : ℝ)).congr (fun x hx => hI x hx)
      (hI t ht)).congr_deriv ?_
    rw [hI t ht, hS t ht]
    norm_num [P₁, Params.δ]
  · refine ((hasDerivWithinAt_const t (Ici 0) (4 / 15 : ℝ)).congr (fun x hx => hS x hx)
      (hS t ht)).congr_deriv ?_
    rw [hI t ht, hS t ht, hrate t ht]
    norm_num [P₁]

/-- The Lyapunov function for `v = id`, `I* = 1/2`, `S* = 3`, `β = 4` at `(1, 6)`. -/
example : lyapunov 4 (1 / 2) 3 id 1 6 = 57 / 8 - 29 / 8 * Real.log 2 := by
  have hi : ∫ i in (1 / 2 : ℝ)..1, (id i - id (1 / 2)) / i = 1 / 2 - 1 / 2 * Real.log 2 := by
    have hpos : ∀ i ∈ uIcc (1 / 2 : ℝ) 1, 0 < i := fun i hi => by
      rw [uIcc_of_le (by norm_num)] at hi
      linarith [hi.1]
    have e : ∀ i ∈ uIcc (1 / 2 : ℝ) 1, (id i - id (1 / 2)) / i = 1 - 1 / 2 * i⁻¹ := by
      intro i hi
      have := hpos i hi
      simp only [id]; field_simp
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_inv (f := fun x => x) (fun x hx => (hpos x hx).ne')
        continuousOn_id).const_mul _),
      intervalIntegral.integral_const_mul, integral_inv_of_pos (by norm_num) (by norm_num)]
    norm_num
  rw [lyapunov, hi, show (6 : ℝ) / 3 = 2 by norm_num, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  ring

end DomainsTest.Biology.Epidemiology.PreisachVaccinationSIR
