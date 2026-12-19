/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib

/-!
# Total-variation contraction under a minorization, specialized bookkeeping

Convention: Mathlib's `tvDist α β` is the total variation of `α - β` on the whole space, so for
probability measures it lies in `[0, 2]` and equals `2 * (α s - β s)` for a Hahn set `s` of
`(β, α)` (`tvDist_eq_two_mul`). Every inequality below is stated for that convention.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Domains.Biology.Ecology.StochasticFoodChain.TVContraction
variable {X : Type*} [MeasurableSpace X]

lemma tvDist_eq_two_mul {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {s : Set X} (hs : IsHahnDecomposition β α s) :
    tvDist α β = 2 * (α.real s - β.real s) := by
  rw [tvDist_comm, hs.tvDist_eq, measureReal_compl hs.measurableSet,
    measureReal_compl hs.measurableSet]
  simp only [probReal_univ]
  ring

/- On a measurable `E ⊆ s` with `β ≤ α` on `s`, integrals of functions nonnegative on `E`
are ordered. -/
lemma setIntegral_le_of_restrict_le {α β : Measure X} [IsFiniteMeasure α]
    {s E : Set X} (hle : β.restrict s ≤ α.restrict s) (hE : MeasurableSet E) (hEs : E ⊆ s)
    {h : X → ℝ} (hm : Measurable h) (hb : ∃ C, ∀ z, |h z| ≤ C) (h0 : ∀ z ∈ E, 0 ≤ h z) :
    ∫ z in E, h z ∂β ≤ ∫ z in E, h z ∂α := by
  have hle' : β.restrict E ≤ α.restrict E := by
    have := Measure.restrict_mono_measure hle E
    rwa [Measure.restrict_restrict hE, Set.inter_eq_left.mpr hEs, Measure.restrict_restrict hE,
      Set.inter_eq_left.mpr hEs] at this
  obtain ⟨C, hC⟩ := hb
  have hint : Integrable h (α.restrict E) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using hC z)
  refine integral_mono_measure hle' ?_ hint
  filter_upwards [ae_restrict_mem hE] with z hz using h0 z hz

/- **Jordan-part estimate.** For probabilities `α, β`, a Hahn set `s` of `(β, α)`, a measurable
`K`, and a measurable `g` with values in `[0, 1]` satisfying `c₁ ≤ g ≤ 1 - c₂` on `K`:
`∫ g dα - ∫ g dβ ≤ (α s - β s) - c₂ μ⁺(K) - c₁ μ⁻(K)`, with `μ⁺(K) = α(s ∩ K) - β(s ∩ K)` and
`μ⁻(K) = β(sᶜ ∩ K) - α(sᶜ ∩ K)` the masses of the Jordan parts of `α - β` on `K`. -/
lemma integral_sub_le {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {s : Set X} (hs : IsHahnDecomposition β α s) {K : Set X} (hK : MeasurableSet K)
    {g : X → ℝ} (hg : Measurable g) (hg0 : ∀ z, 0 ≤ g z) (hg1 : ∀ z, g z ≤ 1)
    {c₁ c₂ : ℝ} (hc₁ : ∀ z ∈ K, c₁ ≤ g z) (hc₂ : ∀ z ∈ K, g z ≤ 1 - c₂) :
    ∫ z, g z ∂α - ∫ z, g z ∂β ≤ (α.real s - β.real s)
      - c₂ * (α.real (s ∩ K) - β.real (s ∩ K))
      - c₁ * (β.real (sᶜ ∩ K) - α.real (sᶜ ∩ K)) := by
  have hsm := hs.measurableSet
  have hb : ∀ c : ℝ, ∃ C, ∀ z, |c - g z| ≤ C := fun c =>
    ⟨|c| + 1, fun z => abs_le.mpr ⟨by linarith [neg_abs_le c, hg0 z, hg1 z],
      by linarith [le_abs_self c, hg0 z, hg1 z]⟩⟩
  have hb' : ∀ c : ℝ, ∃ C, ∀ z, |g z - c| ≤ C := fun c => by
    obtain ⟨C, hC⟩ := hb c; exact ⟨C, fun z => by rw [abs_sub_comm]; exact hC z⟩
  have hgint : ∀ μ : Measure X, [IsFiniteMeasure μ] → Integrable g μ := fun μ _ =>
    Integrable.of_bound hg.aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg0 z)]; exact hg1 z)
  -- four pieces
  have split : ∀ μ : Measure X, [IsFiniteMeasure μ] → ∫ z, g z ∂μ =
      (∫ z in s ∩ K, g z ∂μ) + (∫ z in s \ K, g z ∂μ) + (∫ z in sᶜ ∩ K, g z ∂μ) +
        (∫ z in sᶜ \ K, g z ∂μ) := fun μ _ => by
    rw [integral_inter_add_sdiff hK (hgint μ).integrableOn,
      add_assoc, integral_inter_add_sdiff hK (hgint μ).integrableOn,
      integral_add_compl hsm (hgint μ)]
  have hcint : ∀ (μ : Measure X) [IsFiniteMeasure μ] (E : Set X) (c : ℝ),
      ∫ z in E, (c - g z) ∂μ = c * μ.real E - ∫ z in E, g z ∂μ := fun μ _ E c => by
    rw [integral_sub (integrable_const c) (hgint μ).integrableOn, setIntegral_const, smul_eq_mul,
      mul_comm]
  have hcint' : ∀ (μ : Measure X) [IsFiniteMeasure μ] (E : Set X) (c : ℝ),
      ∫ z in E, (g z - c) ∂μ = ∫ z in E, g z ∂μ - c * μ.real E := fun μ _ E c => by
    rw [integral_sub (hgint μ).integrableOn (integrable_const c), setIntegral_const, smul_eq_mul,
      mul_comm]
  -- piece 1: `s ∩ K`, compare `1 - c₂ - g ≥ 0`
  have p1 := setIntegral_le_of_restrict_le (h := fun z => (1 - c₂) - g z) hs.le_on
    (hsm.inter hK) inter_subset_left (measurable_const.sub hg) (hb (1 - c₂))
    (fun z hz => by linarith [hc₂ z hz.2])
  rw [hcint, hcint] at p1
  -- piece 2: `s \ K`, compare `1 - g ≥ 0`
  have p2 := setIntegral_le_of_restrict_le (h := fun z => 1 - g z) hs.le_on (hsm.diff hK)
    sdiff_subset (measurable_const.sub hg) (hb 1) (fun z _ => by linarith [hg1 z])
  rw [hcint, hcint] at p2
  -- piece 3: `sᶜ ∩ K`, compare `g - c₁ ≥ 0` with `α ≤ β` there
  have hle_c : α.restrict sᶜ ≤ β.restrict sᶜ := hs.ge_on_compl
  have p3 := setIntegral_le_of_restrict_le (h := fun z => g z - c₁) hle_c
    (hsm.compl.inter hK) inter_subset_left (hg.sub measurable_const) (hb' c₁)
    (fun z hz => by linarith [hc₁ z hz.2])
  rw [hcint', hcint'] at p3
  -- piece 4: `sᶜ \ K`, compare `g ≥ 0`
  have p4 := setIntegral_le_of_restrict_le hle_c (hsm.compl.diff hK) sdiff_subset hg
    ⟨1, fun z => by rw [abs_of_nonneg (hg0 z)]; exact hg1 z⟩ (fun z _ => hg0 z)
  have hαs : α.real s = α.real (s ∩ K) + α.real (s \ K) :=
    (measureReal_inter_add_sdiff (s := s) hK).symm
  have hβs : β.real s = β.real (s ∩ K) + β.real (s \ K) :=
    (measureReal_inter_add_sdiff (s := s) hK).symm
  rw [split α, split β]
  nlinarith [p1, p2, p3, p4, hαs, hβs]

/- **One-step contraction under a minorization.** `R` is a family of probability measures with
`z ↦ R z A` measurable, minorized on `K` by `c • ν` with the *same* `ν` for every `z ∈ K`.
If `α' = αR` and `β' = βR` (as set functions), then, with Mathlib's `[0, 2]` normalization of
`tvDist`, `tvDist α' β' ≤ tvDist α β - 2c (tvDist α β / 2 - α Kᶜ - β Kᶜ)`.
Here `tvDist α β / 2 - α Kᶜ - β Kᶜ` is a lower bound for both Jordan masses of `α - β` on `K`. -/
theorem tvDist_comp_le {α β α' β' : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    [IsProbabilityMeasure α'] [IsProbabilityMeasure β']
    (R : X → Measure X) (hR : ∀ z, IsProbabilityMeasure (R z))
    (hRm : ∀ A, MeasurableSet A → Measurable (fun z => R z A))
    (hα' : ∀ A, MeasurableSet A → α' A = ∫⁻ z, R z A ∂α)
    (hβ' : ∀ A, MeasurableSet A → β' A = ∫⁻ z, R z A ∂β)
    {K : Set X} (hK : MeasurableSet K) {c : ℝ} (hc : 0 ≤ c) {ν : Measure X}
    [IsProbabilityMeasure ν]
    (hmin : ∀ z ∈ K, ∀ A, MeasurableSet A → ENNReal.ofReal c * ν A ≤ R z A) :
    tvDist α' β' ≤ tvDist α β - 2 * c * (tvDist α β / 2 - α.real Kᶜ - β.real Kᶜ) := by
  obtain ⟨s', hs'⟩ := exists_isHahnDecomposition β' α'
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition β α
  have hs'm := hs'.measurableSet
  have hsm := hs.measurableSet
  set g : X → ℝ := fun z => (R z s').toReal with hg_def
  have hgm : Measurable g := (hRm s' hs'm).ennreal_toReal
  have hg0 : ∀ z, 0 ≤ g z := fun z => ENNReal.toReal_nonneg
  have hg1 : ∀ z, g z ≤ 1 := fun z => by
    have := hR z
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  have hreal : ∀ (μ μ' : Measure X) [IsProbabilityMeasure μ],
      (∀ A, MeasurableSet A → μ' A = ∫⁻ z, R z A ∂μ) → μ'.real s' = ∫ z, g z ∂μ :=
    fun μ μ' _ h => by
      rw [Measure.real, h s' hs'm, integral_toReal (hRm s' hs'm).aemeasurable
        (Eventually.of_forall fun z => by have := hR z; exact measure_lt_top _ _)]
  have hc₁ : ∀ z ∈ K, c * ν.real s' ≤ g z := fun z hz => by
    have := hR z
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (hmin z hz s' hs'm)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h
    exact h
  have hc₂ : ∀ z ∈ K, g z ≤ 1 - c * ν.real s'ᶜ := fun z hz => by
    have := hR z
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (hmin z hz s'ᶜ hs'm.compl)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h
    have h' : c * ν.real s'ᶜ ≤ (R z).real s'ᶜ := h
    have : (R z).real s'ᶜ = 1 - g z := by
      rw [measureReal_compl hs'm, probReal_univ]; rfl
    linarith
  have key := integral_sub_le hs hK hgm hg0 hg1 hc₁ hc₂
  rw [← hreal α α' hα', ← hreal β β' hβ'] at key
  have htv' := tvDist_eq_two_mul hs'
  have htv := tvDist_eq_two_mul hs
  -- bookkeeping of the Jordan masses on `K`
  have hνs : ν.real s' + ν.real s'ᶜ = 1 := by
    rw [measureReal_compl hs'm, probReal_univ]; ring
  have hαs : α.real s = α.real (s ∩ K) + α.real (s \ K) :=
    (measureReal_inter_add_sdiff (s := s) hK).symm
  have hβsc : β.real sᶜ = β.real (sᶜ ∩ K) + β.real (sᶜ \ K) :=
    (measureReal_inter_add_sdiff (s := sᶜ) hK).symm
  have hαsc : α.real sᶜ = α.real (sᶜ ∩ K) + α.real (sᶜ \ K) :=
    (measureReal_inter_add_sdiff (s := sᶜ) hK).symm
  have hβs : β.real s = β.real (s ∩ K) + β.real (s \ K) :=
    (measureReal_inter_add_sdiff (s := s) hK).symm
  have h1 : α.real (s \ K) ≤ α.real Kᶜ := measureReal_mono (fun z hz => hz.2)
  have h2 : β.real (sᶜ \ K) ≤ β.real Kᶜ := measureReal_mono (fun z hz => hz.2)
  have h3 : 0 ≤ β.real (s \ K) := measureReal_nonneg
  have h4 : 0 ≤ α.real (sᶜ \ K) := measureReal_nonneg
  have hαc : α.real sᶜ = 1 - α.real s := by rw [measureReal_compl hsm, probReal_univ]
  have hβc : β.real sᶜ = 1 - β.real s := by rw [measureReal_compl hsm, probReal_univ]
  have hν1 : 0 ≤ ν.real s' := measureReal_nonneg
  have hν2 : 0 ≤ ν.real s'ᶜ := measureReal_nonneg
  have hP : tvDist α β / 2 - α.real Kᶜ - β.real Kᶜ ≤ α.real (s ∩ K) - β.real (s ∩ K) := by
    linarith [measureReal_nonneg (μ := β) (s := Kᶜ)]
  have hM : tvDist α β / 2 - α.real Kᶜ - β.real Kᶜ ≤ β.real (sᶜ ∩ K) - α.real (sᶜ ∩ K) := by
    linarith [measureReal_nonneg (μ := α) (s := Kᶜ)]
  have e1 := mul_le_mul_of_nonneg_left hP (mul_nonneg hc hν2)
  have e2 := mul_le_mul_of_nonneg_left hM (mul_nonneg hc hν1)
  have hcL : c * (tvDist α β / 2 - α.real Kᶜ - β.real Kᶜ) =
      c * ν.real s'ᶜ * (tvDist α β / 2 - α.real Kᶜ - β.real Kᶜ) +
      c * ν.real s' * (tvDist α β / 2 - α.real Kᶜ - β.real Kᶜ) := by
    have : c = c * ν.real s'ᶜ + c * ν.real s' := by rw [← mul_add, add_comm, hνs, mul_one]
    conv_lhs => rw [this]
    ring
  rw [htv']
  linarith

/- A Markov-kernel family does not increase the total-variation distance to an invariant law. -/
lemma tvDist_antitone (Q : ℝ≥0 → X → Measure X) (hQ : ∀ t z, IsProbabilityMeasure (Q t z))
    (hQm : ∀ t A, MeasurableSet A → Measurable (fun z => Q t z A)) {x : X}
    (hCK : ∀ t s A, MeasurableSet A → Q (t + s) x A = ∫⁻ y, Q s y A ∂(Q t x))
    (π : Measure X) [IsProbabilityMeasure π]
    (hinv : ∀ t A, MeasurableSet A → ∫⁻ y, Q t y A ∂π = π A) :
    Antitone (fun t => tvDist (Q t x) π) := by
  intro t t' htt'
  obtain ⟨s, rfl⟩ : ∃ s, t' = t + s := ⟨t' - t, (add_tsub_cancel_of_le htt').symm⟩
  have := hQ t x
  have := hQ (t + s) x
  have h := tvDist_comp_le (α := Q t x) (β := π) (α' := Q (t + s) x) (β' := π) (Q s) (hQ s)
    (hQm s) (fun A hA => hCK t s A hA) (fun A hA => (hinv s A hA).symm) MeasurableSet.univ
    le_rfl (ν := π) (fun z _ A _ => by simp)
  simpa using h

/- Real-variable core of the convergence argument. `D` is antitone with values in `[0, 2]`;
for every `η > 0` there are a lag `t₀`, a constant `c > 0` and a `[0,1]`-valued `f` (the
probability of a good set at time `t`) with the one-step bound
`D (t + t₀) ≤ D t - 2c (D t / 2 - (1 - f t) - η)` and the Cesàro bound
`1 - η - δ ≤ (1/T) ∫₀ᵀ f` eventually, for every `δ > 0`. Then `D t → 0`. -/
lemma tendsto_zero_of_step (D : ℝ≥0 → ℝ) (hanti : Antitone D) (hD0 : ∀ t, 0 ≤ D t)
    (hD2 : ∀ t, D t ≤ 2)
    (hgood : ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∃ f : ℝ≥0 → ℝ,
      (∀ t, 0 ≤ f t ∧ f t ≤ 1) ∧
      (∀ t, D (t + t₀) ≤ D t - 2 * c * (D t / 2 - (1 - f t) - η)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ≥0 in atTop,
        1 - η - δ ≤ (T : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal) :
    Tendsto D atTop (𝓝 0) := by
  have hbdd : BddBelow (Set.range D) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hD0 t⟩
  have hlim : Tendsto D atTop (𝓝 (⨅ t, D t)) := tendsto_atTop_ciInf hanti hbdd
  obtain ⟨L, hLdef⟩ : ∃ L, L = ⨅ t, D t := ⟨_, rfl⟩
  rw [← hLdef] at hlim
  have hLle : ∀ t, L ≤ D t := fun t => hLdef ▸ ciInf_le hbdd t
  have hL0 : 0 ≤ L := hLdef ▸ le_ciInf hD0
  have hL2 : L ≤ 2 := (hLle 0).trans (hD2 0)
  suffices hLz : L = 0 by rw [← hLz]; exact hlim
  by_contra hne
  have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
  obtain ⟨t₀, c, hc, f, hf, hstep, hces⟩ := hgood (L / 8) (by positivity)
  have hdiff : Tendsto (fun t => D t - D (t + t₀)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun t => D (t + t₀)) atTop (𝓝 L) :=
      hlim.comp (tendsto_atTop_mono (fun t => (le_self_add : t ≤ t + t₀)) tendsto_id)
    simpa using hlim.sub h2
  have hev : ∀ᶠ t in atTop, D t - D (t + t₀) ≤ 2 * c * (L / 8) :=
    hdiff.eventually (ge_mem_nhds (by positivity))
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
  have hout : ∀ t, T₀ ≤ t → f t ≤ 1 - L / 4 := fun t ht => by
    have h1 := hstep t
    have h2 := hT₀ t ht
    have h3 := hLle t
    have key : 2 * c * (D t / 2 - (1 - f t) - L / 8) ≤ 2 * c * (L / 8) := by linarith
    have key' : D t / 2 - (1 - f t) - L / 8 ≤ L / 8 :=
      le_of_mul_le_mul_left key (by positivity)
    linarith
  -- eventually the Cesàro average is at most `1 - 7L/32`
  have hupper : ∀ᶠ T : ℝ≥0 in atTop,
      (T : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(T : ℝ), f s.toNNReal ≤ 1 - 7 * L / 32 := by
    refine eventually_atTop.mpr ⟨max T₀ (Real.toNNReal (32 * T₀ / L + 1)), fun T hT => ?_⟩
    have hTT₀ : (T₀ : ℝ) ≤ T := by exact_mod_cast (le_max_left _ _).trans hT
    have hTbig : 32 * (T₀ : ℝ) / L + 1 ≤ T := by
      have := (le_max_right _ _).trans hT
      have h' := (Real.toNNReal_le_iff_le_coe).mp this
      exact h'
    have hTpos : 0 < (T : ℝ) := by
      have : 0 ≤ 32 * (T₀ : ℝ) / L := by positivity
      linarith
    by_cases hint : IntervalIntegrable (fun s : ℝ => f s.toNNReal) MeasureTheory.volume 0 T
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (by
          rw [Set.uIcc_of_le (NNReal.coe_nonneg T₀), Set.uIcc_of_le (NNReal.coe_nonneg T)]
          exact Set.Icc_subset_Icc le_rfl hTT₀))
        (hint.mono_set (by
          rw [Set.uIcc_of_le hTT₀, Set.uIcc_of_le (NNReal.coe_nonneg T)]
          exact Set.Icc_subset_Icc (NNReal.coe_nonneg T₀) le_rfl))
      have hA : ∫ s in (0 : ℝ)..(T₀ : ℝ), f s.toNNReal ≤ ∫ s in (0 : ℝ)..(T₀ : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (NNReal.coe_nonneg T₀)
          (hint.mono_set (by
            rw [Set.uIcc_of_le (NNReal.coe_nonneg T₀), Set.uIcc_of_le (NNReal.coe_nonneg T)]
            exact Set.Icc_subset_Icc le_rfl hTT₀))
          intervalIntegrable_const (fun s _ => (hf _).2)
      have hB : ∫ s in (T₀ : ℝ)..(T : ℝ), f s.toNNReal ≤
          ∫ s in (T₀ : ℝ)..(T : ℝ), (1 - L / 4 : ℝ) :=
        intervalIntegral.integral_mono_on hTT₀
          (hint.mono_set (by
            rw [Set.uIcc_of_le hTT₀, Set.uIcc_of_le (NNReal.coe_nonneg T)]
            exact Set.Icc_subset_Icc (NNReal.coe_nonneg T₀) le_rfl))
          intervalIntegrable_const (fun s hs => hout _ (by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg T₀).trans hs.1)]
            exact hs.1))
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hA hB
      rw [← hsplit]
      have hsum : (∫ s in (0 : ℝ)..(T₀ : ℝ), f s.toNNReal) +
          (∫ s in (T₀ : ℝ)..(T : ℝ), f s.toNNReal) ≤ (T₀ : ℝ) + (T : ℝ) * (1 - L / 4) := by
        have := mul_nonneg (NNReal.coe_nonneg T₀) (show (0 : ℝ) ≤ 1 - L / 4 by linarith)
        nlinarith
      have hT₀small : (T₀ : ℝ) ≤ (L / 32) * T := by
        have h1 : 32 * (T₀ : ℝ) / L ≤ T := by linarith
        rw [div_le_iff₀ hLpos] at h1
        linarith
      rw [inv_mul_le_iff₀ hTpos]
      nlinarith
    · rw [intervalIntegral.integral_undef hint, mul_zero]
      linarith
  obtain ⟨T, hT1, hT2⟩ := ((hces (L / 16) (by positivity)).and hupper).exists
  linarith

/- **Qualitative total-variation convergence from a common minorization on large sets.**
For every `η > 0` (hypothesis `hgood`) there must be a measurable `K` carrying all but `η` of
`π`, on which the kernel at one lag `t₀` is minorized by `c • ν` with a single `ν` common to all
of `K`, and which the path started at `x` occupies a fraction at least `1 - η` of the time on
average. Requiring `K` to carry nearly all of `π`'s mass, with one common `ν`, is what rules out
periodic behaviour: in the two-state flip chain the only `K` with small `π`-complement contains
both states, whose transition laws `δ₁` and `δ₀` have no common part. -/
theorem tendsto_tvDist_of_minorization (Q : ℝ≥0 → X → Measure X)
    (hQ : ∀ t z, IsProbabilityMeasure (Q t z))
    (hQm : ∀ t A, MeasurableSet A → Measurable (fun z => Q t z A)) {x : X}
    (hCK : ∀ t s A, MeasurableSet A → Q (t + s) x A = ∫⁻ y, Q s y A ∂(Q t x))
    (π : Measure X) [IsProbabilityMeasure π]
    (hinv : ∀ t A, MeasurableSet A → ∫⁻ y, Q t y A ∂π = π A)
    (hgood : ∀ η : ℝ, 0 < η → ∃ K, MeasurableSet K ∧ π.real Kᶜ ≤ η ∧
      (∃ t₀ : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∃ ν : Measure X, IsProbabilityMeasure ν ∧
        ∀ z ∈ K, ∀ A, MeasurableSet A → ENNReal.ofReal c * ν A ≤ Q t₀ z A) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ T : ℝ≥0 in atTop,
        1 - η - δ ≤ (T : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(T : ℝ), (Q s.toNNReal x K).toReal) :
    Tendsto (fun t => tvDist (Q t x) π) atTop (𝓝 0) := by
  refine tendsto_zero_of_step _ (tvDist_antitone Q hQ hQm hCK π hinv)
    (fun t => ENNReal.toReal_nonneg) (fun t => ?_) ?_
  · have := hQ t x
    have := tvDist_le_add (μ := Q t x) (ν := π)
    simp only [probReal_univ] at this
    linarith
  intro η hη
  obtain ⟨K, hK, hπK, ⟨t₀, c, hc, ν, hν, hmin⟩, hces⟩ := hgood η hη
  refine ⟨t₀, c, hc, fun t => (Q t x K).toReal, fun t => ⟨ENNReal.toReal_nonneg, ?_⟩,
    fun t => ?_, hces⟩
  · have := hQ t x
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  · have := hQ t x
    have := hQ (t + t₀) x
    have h := tvDist_comp_le (Q t₀) (hQ t₀) (hQm t₀) (fun A hA => hCK t t₀ A hA)
      (fun A hA => (hinv t₀ A hA).symm) hK hc.le hmin
    have hcomp : (Q t x).real Kᶜ = 1 - (Q t x K).toReal := by
      rw [measureReal_compl hK, probReal_univ]; rfl
    rw [hcomp] at h
    have hmono := mul_le_mul_of_nonneg_left hπK (show (0 : ℝ) ≤ 2 * c by positivity)
    simp only
    nlinarith

/- `|α A - β A| ≤ tvDist α β` for probability measures. -/
lemma abs_sub_le_tvDist {α β : Measure X} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {A : Set X} (hA : MeasurableSet A) : |α.real A - β.real A| ≤ tvDist α β := by
  have one : ∀ (α β : Measure X) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      α.real A - β.real A ≤ tvDist α β := fun α β _ _ => by
    obtain ⟨s, hs⟩ := exists_isHahnDecomposition β α
    have h := integral_sub_le hs MeasurableSet.empty (g := A.indicator 1)
      (measurable_one.indicator hA) (fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z)
      (fun z => Set.indicator_le_self' (fun _ _ => zero_le_one) z |>.trans (le_of_eq rfl))
      (c₁ := 0) (c₂ := 0) (fun z hz => absurd hz (Set.notMem_empty z))
      (fun z hz => absurd hz (Set.notMem_empty z))
    rw [integral_indicator_one hA, integral_indicator_one hA] at h
    have htv := tvDist_eq_two_mul hs
    have hle : α.real s - β.real s ≥ 0 := by
      have := tvDist_eq_two_mul hs
      have h0 : 0 ≤ tvDist α β := ENNReal.toReal_nonneg
      linarith
    simp only [zero_mul, sub_zero] at h
    linarith
  rw [abs_le]
  constructor
  · have := one β α; rw [tvDist_comm] at this; linarith
  · exact one α β

/- **Uniqueness.** An invariant probability `π'` concentrated on a set `S` from every point of
which the kernel converges to `π` in total variation equals `π`. -/
theorem eq_of_tendsto_tvDist (Q : ℝ≥0 → X → Measure X)
    (hQ : ∀ t z, IsProbabilityMeasure (Q t z))
    (hQm : ∀ t A, MeasurableSet A → Measurable (fun z => Q t z A))
    (π π' : Measure X) [IsProbabilityMeasure π] [IsProbabilityMeasure π']
    (hinv' : ∀ t A, MeasurableSet A → ∫⁻ y, Q t y A ∂π' = π' A) {S : Set X} (hS : π' Sᶜ = 0)
    (hconv : ∀ y ∈ S, Tendsto (fun t => tvDist (Q t y) π) atTop (𝓝 0)) : π' = π := by
  ext A hA
  have hlim : Tendsto (fun m : ℕ => ∫ y, (Q (m : ℝ≥0) y A).toReal ∂π') atTop
      (𝓝 (∫ _y, π.real A ∂π')) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => ?_)
      (integrable_const 1) (fun m => Eventually.of_forall fun y => ?_) ?_
    · exact ((hQm _ A hA).ennreal_toReal).aestronglyMeasurable
    · have := hQ (m : ℝ≥0) y
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    · have hSae : ∀ᵐ y ∂π', y ∈ S := by
        rw [ae_iff]; simpa [Set.compl_def] using hS
      filter_upwards [hSae] with y hy
      have htv := (hconv y hy).comp tendsto_natCast_atTop_atTop
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun m => dist_nonneg)
        (fun m => ?_) htv)
      have := hQ (m : ℝ≥0) y
      rw [Real.dist_eq]
      exact abs_sub_le_tvDist hA
  have hconst : ∀ m : ℕ, ∫ y, (Q (m : ℝ≥0) y A).toReal ∂π' = π'.real A := fun m => by
    rw [integral_toReal ((hQm _ A hA).aemeasurable)
      (Eventually.of_forall fun y => by have := hQ (m : ℝ≥0) y; exact measure_lt_top _ _),
      hinv' _ A hA]
    rfl
  simp only [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul] at hlim
  have heq : π'.real A = π.real A := tendsto_nhds_unique tendsto_const_nhds hlim
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp heq

end Domains.Biology.Ecology.StochasticFoodChain.TVContraction
