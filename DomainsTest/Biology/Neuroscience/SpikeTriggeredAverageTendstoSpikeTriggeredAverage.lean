/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Tests for the consistency of the spike-triggered average

* `spikeTriggeredAverage` computed from the definition: it is `0` with no pairs and whenever
  the first `N` responses sum to `0` (the convention `0⁻¹ = 0`), including responses `1` and `-1`
  that cancel while the weighted stimulus sum does not, it reads only the first `N` pairs, and two
  pairs with responses `1` and `3` give `(1/4) • (x₀ + 3 • x₁)`;
* `covMatrix` is the uncentered second-moment matrix: for a point mass at `v` it is `v vᵀ`, so a
  point mass at `1` in `ℝ¹` has `covMatrix = 1` while its covariance
  `Σ₀₀ - (∫ x₀)²` is `0`;
* a spherically symmetric law is elliptically symmetric (take `A = 1`);
* the filter projection of the limit is the response-normalized gain, nonzero and of the gain's
  sign;
* non-vacuity: every hypothesis of `tendsto_spikeTriggeredAverage` holds for i.i.d. stimuli
  uniform on `{e, -e}` in `ℝ¹` (a spherically symmetric law), filter `k = e` and the threshold
  nonlinearity `g s = 1` for `s > 0`, `0` otherwise, on an infinite product of the stimulus law.
  There `E[g(k · x)] = 1/2`, `kᵀ Σ k = 1` and the gain is `1/2`, so `κ = 1` and the theorem gives
  `STA_N → e` almost surely.

Sources: L. Paninski, "Convergence properties of three spike-triggered analysis techniques",
Network: Comput. Neural Syst. 14 (2003) 437–464, Theorem 1 and Appendix A.1.
-/

namespace DomainsTest.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset Function
open scoped ENNReal
open WantedExt.Biology.Neuroscience.SpikeTriggeredAverageWanted

/-! ### The spike-triggered average, from the definition -/

/-- With no pairs the spike-triggered average is `0`. -/
example {n : ℕ} {Ω : Type*} (Z : ℕ → Ω → (Fin n → ℝ) × ℝ) (ω : Ω) :
    spikeTriggeredAverage Z 0 ω = 0 := by
  simp [spikeTriggeredAverage]

/-- When the first `N` responses are all `0`, the spike-triggered average is `0` whatever the
stimuli, by the convention `0⁻¹ = 0`. -/
example {n : ℕ} {Ω : Type*} (Z : ℕ → Ω → (Fin n → ℝ) × ℝ) (N : ℕ) (ω : Ω)
    (h : ∀ i < N, (Z i ω).2 = 0) : spikeTriggeredAverage Z N ω = 0 := by
  have h0 : ∑ i ∈ range N, (Z i ω).2 = 0 := sum_eq_zero fun i hi => h i (mem_range.1 hi)
  simp [spikeTriggeredAverage, h0]

/-- Whenever the first `N` responses sum to `0`, the spike-triggered average is `0`, whatever
the stimuli and even when individual responses are nonzero (the convention `0⁻¹ = 0`). -/
example {n : ℕ} {Ω : Type*} (Z : ℕ → Ω → (Fin n → ℝ) × ℝ) (N : ℕ) (ω : Ω)
    (h : ∑ i ∈ range N, (Z i ω).2 = 0) : spikeTriggeredAverage Z N ω = 0 := by
  simp [spikeTriggeredAverage, h]

/-- Cancelling responses: stimulus `x₀` with response `1`, then `x₁` with response `-1`. -/
def cancellingPairs {n : ℕ} (x₀ x₁ : Fin n → ℝ) : ℕ → Unit → (Fin n → ℝ) × ℝ :=
  fun i _ => if i = 0 then (x₀, 1) else (x₁, -1)

/-- Responses `1` and `-1` cancel, so `STA_2 = 0` although the weighted sum `x₀ - x₁` need not
be `0`: here `x₀ = (1, 0)` and `x₁ = (0, 2)`. -/
example : spikeTriggeredAverage (cancellingPairs ![1, 0] ![0, 2]) 2 () = 0 ∧
    ∑ i ∈ range 2, (cancellingPairs ![(1 : ℝ), 0] ![0, 2] i ()).2 •
      (cancellingPairs ![(1 : ℝ), 0] ![0, 2] i ()).1 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simp [spikeTriggeredAverage, cancellingPairs, sum_range_succ]
  · intro h
    have h0 := congrFun h 0
    simp [cancellingPairs, sum_range_succ] at h0

/-- Two stimulus–response pairs: stimulus `x₀` with response `1`, then `x₁` with response `3`. -/
def twoPairs {n : ℕ} (x₀ x₁ : Fin n → ℝ) : ℕ → Unit → (Fin n → ℝ) × ℝ :=
  fun i _ => if i = 0 then (x₀, 1) else (x₁, 3)

/-- The average of the first pair alone is its stimulus: later pairs are not read. -/
example {n : ℕ} (x₀ x₁ : Fin n → ℝ) : spikeTriggeredAverage (twoPairs x₀ x₁) 1 () = x₀ := by
  simp [spikeTriggeredAverage, twoPairs]

/-- Responses `1` and `3` weight the two stimuli: `STA_2 = (1/4) • (x₀ + 3 • x₁)`. -/
example {n : ℕ} (x₀ x₁ : Fin n → ℝ) :
    spikeTriggeredAverage (twoPairs x₀ x₁) 2 () = (1 / 4 : ℝ) • (x₀ + (3 : ℝ) • x₁) := by
  simp only [spikeTriggeredAverage, twoPairs, sum_range_succ, sum_range_zero]
  norm_num

/-- The same computation in `ℝ²`: `x₀ = (1, 0)` and `x₁ = (0, 2)` give `(1/4, 3/2)`. -/
example : spikeTriggeredAverage (twoPairs ![1, 0] ![0, 2]) 2 () = ![1 / 4, 3 / 2] := by
  ext i
  fin_cases i <;>
    simp [spikeTriggeredAverage, twoPairs, sum_range_succ] <;> norm_num

/-! ### The uncentered second-moment matrix -/

/-- For a point mass at `v`, `covMatrix` is the outer product `v vᵀ`. -/
example {n : ℕ} (v : Fin n → ℝ) :
    covMatrix (Measure.dirac v) = Matrix.of fun i j => v i * v j := by
  ext i j
  simp [covMatrix]

/-- A point mass at `1` in `ℝ¹` has `covMatrix = 1` while its covariance
`Σ₀₀ - (∫ x₀)²` is `0`: `covMatrix` does not center. -/
example : covMatrix (Measure.dirac (fun _ : Fin 1 => (1 : ℝ))) = 1 ∧
    covMatrix (Measure.dirac (fun _ : Fin 1 => (1 : ℝ))) 0 0 -
      (∫ x, x 0 ∂Measure.dirac (fun _ : Fin 1 => (1 : ℝ))) ^ 2 = 0 := by
  refine ⟨?_, by simp [covMatrix]⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [covMatrix]

/-! ### Spherical and elliptical laws -/

/-- A spherically symmetric law is elliptically symmetric, with `A = 1`. -/
example {n : ℕ} (ρ : Measure (Fin n → ℝ)) (h : IsSpherical ρ) : IsElliptical ρ :=
  ⟨1, by simp, ρ, h, by simp⟩

/-! ### The filter projection of the limit -/

example {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → (Fin n → ℝ) × ℝ)
    (hmeas : ∀ i, Measurable (Z i)) (hindep : Pairwise ((· ⟂ᵢ[P] ·) on Z))
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P)
    (hell : IsElliptical (P.map fun ω => (Z 0 ω).1))
    (hsq : ∀ i j, Integrable (fun ω => (Z 0 ω).1 i * (Z 0 ω).1 j) P)
    (hy : ∀ ω, 0 ≤ (Z 0 ω).2) (hyint : Integrable (fun ω => (Z 0 ω).2) P)
    (hyx : Integrable (fun ω => (Z 0 ω).2 * ‖(Z 0 ω).1‖) P)
    (k : Fin n → ℝ) (g : ℝ → ℝ) (hg : Measurable g) (hg0 : ∀ s, 0 ≤ g s)
    (hgint : Integrable (fun ω => g (k ⬝ᵥ (Z 0 ω).1)) P)
    (hgs : Integrable (fun ω => g (k ⬝ᵥ (Z 0 ω).1) * (k ⬝ᵥ (Z 0 ω).1)) P)
    (hLN : ∀ φ : (Fin n → ℝ) → ℝ, Measurable φ → (∃ M, ∀ x, |φ x| ≤ M) →
      ∫ ω, (Z 0 ω).2 * φ (Z 0 ω).1 ∂P = ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) * φ (Z 0 ω).1 ∂P)
    (hgpos : 0 < ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) ∂P)
    (hkSk : 0 < k ⬝ᵥ covMatrix (P.map fun ω => (Z 0 ω).1) *ᵥ k)
    (hgain : ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) * (k ⬝ᵥ (Z 0 ω).1) ∂P ≠ 0) :
    let gain := ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) * (k ⬝ᵥ (Z 0 ω).1) ∂P
    let mean := ∫ ω, g (k ⬝ᵥ (Z 0 ω).1) ∂P
    ∀ᵐ ω ∂P, Tendsto (fun N => k ⬝ᵥ spikeTriggeredAverage Z N ω) atTop
      (𝓝 (gain / mean)) ∧ gain / mean ≠ 0 ∧
      (0 < gain / mean ↔ 0 < gain) ∧ (gain / mean < 0 ↔ gain < 0) := by
  dsimp only
  have h := tendsto_spikeTriggeredAverage P Z hmeas hindep hident hell hsq hy hyint hyx
    k g hg hg0 hgint hgs hLN hgpos hkSk hgain
  have hcancel (a b c : ℝ) (hc : c ≠ 0) : (a / (b * c)) * c = a / b := by
    rw [div_eq_mul_inv, _root_.mul_inv_rev, div_eq_mul_inv, mul_comm c⁻¹ b⁻¹,
      mul_assoc, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  filter_upwards [h] with ω hω
  refine ⟨?_, div_ne_zero hgain hgpos.ne', ?_, ?_⟩
  · have hp := ((continuous_const.dotProduct continuous_id :
        Continuous (fun x : Fin n → ℝ => k ⬝ᵥ x)).tendsto _).comp hω
    simpa only [Function.comp_def, dotProduct_smul, smul_eq_mul,
      hcancel _ _ _ hkSk.ne'] using hp
  · exact div_pos_iff_of_pos_right hgpos
  · rw [div_lt_iff₀ hgpos, zero_mul]

/-! ### Non-vacuity: i.i.d. stimuli uniform on `{e, -e}` in `ℝ¹` -/

/-- The unit vector of `ℝ¹`, used as the stimulus and as the filter. -/
def e : Fin 1 → ℝ := fun _ => 1

/-- The stimulus law: uniform on `{e, -e}`. -/
noncomputable def stim : Measure (Fin 1 → ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac e + Measure.dirac (-e))

instance : IsProbabilityMeasure stim := ⟨by
  simp only [stim, smul_apply, add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

theorem integrable_stim (f : (Fin 1 → ℝ) → ℝ) : Integrable f stim :=
  (integrable_add_measure.2 ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩).smul_measure
    (by simp)

theorem integral_stim (f : (Fin 1 → ℝ) → ℝ) : ∫ x, f x ∂stim = (f e + f (-e)) / 2 := by
  rw [stim, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp [div_eq_inv_mul]

/-- In `ℝ¹` an orthogonal matrix acts as `±1`, and the stimulus law is symmetric, so it is
spherically symmetric. -/
theorem isSpherical_stim : IsSpherical stim := by
  intro O hO
  have hsq : O 0 0 * O 0 0 = 1 := by
    simpa [Matrix.mul_apply] using
      congrFun (congrFun ((mem_orthogonalGroup_iff (Fin 1) ℝ).1 hO) 0) 0
  have hOe : O *ᵥ e = fun _ => O 0 0 := by
    ext i
    fin_cases i
    simp [Matrix.mulVec, dotProduct, e]
  have hm : Measurable fun x : Fin 1 → ℝ => O *ᵥ x :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  rw [stim, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm, Measure.map_dirac' hm,
    Measure.map_dirac' hm, Matrix.mulVec_neg, hOe]
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · rw [h]
    rfl
  · have hne : (fun _ : Fin 1 => (-1 : ℝ)) = -e := rfl
    rw [h, hne, neg_neg, add_comm]

/-- The threshold nonlinearity: one expected spike for a positive filter output, none
otherwise. -/
noncomputable def thr (s : ℝ) : ℝ := if 0 < s then 1 else 0

theorem measurable_thr : Measurable thr :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

/-- The sample space: an i.i.d. sequence of stimuli. -/
noncomputable abbrev iidLaw : Measure (ℕ → Fin 1 → ℝ) := Measure.infinitePi fun _ => stim

/-- The pairs: the `i`th stimulus and the response `g(e · x_i)`. The response equals its
conditional mean, so the LN identity holds by `rfl`. -/
noncomputable def pairs (i : ℕ) (ω : ℕ → Fin 1 → ℝ) : (Fin 1 → ℝ) × ℝ :=
  (ω i, thr (e ⬝ᵥ ω i))

theorem measurable_dot : Measurable fun x : Fin 1 → ℝ => e ⬝ᵥ x :=
  (continuous_const.dotProduct continuous_id).measurable

theorem measurable_pairFun : Measurable fun x : Fin 1 → ℝ => (x, thr (e ⬝ᵥ x)) :=
  measurable_id.prodMk (measurable_thr.comp measurable_dot)

theorem integrable_P (f : (Fin 1 → ℝ) → ℝ) (hf : Measurable f) :
    Integrable (fun ω : ℕ → Fin 1 → ℝ => f (ω 0)) iidLaw := by
  have := integrable_stim f
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ => stim) 0] at this
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).1 this

theorem integral_P (f : (Fin 1 → ℝ) → ℝ) (hf : Measurable f) :
    ∫ ω, f (ω 0) ∂iidLaw = (f e + f (-e)) / 2 := by
  rw [← integral_stim, ← Measure.infinitePi_map_eval (fun _ : ℕ => stim) 0,
    integral_map (measurable_pi_apply 0).aemeasurable hf.aestronglyMeasurable]

theorem law_pairs (i : ℕ) : iidLaw.map (pairs i) = stim.map fun x => (x, thr (e ⬝ᵥ x)) := by
  calc iidLaw.map (pairs i) = (iidLaw.map fun ω => ω i).map fun x => (x, thr (e ⬝ᵥ x)) :=
        (Measure.map_map measurable_pairFun (measurable_pi_apply i)).symm
    _ = _ := by rw [Measure.infinitePi_map_eval]

theorem law_stimulus : (iidLaw.map fun ω => (pairs 0 ω).1) = stim :=
  Measure.infinitePi_map_eval (fun _ : ℕ => stim) 0

theorem covMatrix_stim : covMatrix stim = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [covMatrix, integral_stim, e]

/-- **Non-vacuity of `tendsto_spikeTriggeredAverage`.** For i.i.d. stimuli uniform on `{e, -e}`,
filter `e` and responses `g(e · x_i)` with the threshold nonlinearity, every hypothesis holds,
with `E[g(e · x)] = 1/2`, `eᵀ Σ e = 1` and gain `1/2`; the theorem then gives
`STA_N → κ Σ e = e` almost surely. -/
example : ∀ᵐ ω ∂iidLaw, Tendsto (fun N => spikeTriggeredAverage pairs N ω) atTop (𝓝 e) := by
  have hmeas : ∀ i, Measurable (pairs i) := fun i =>
    measurable_pairFun.comp (measurable_pi_apply i)
  have hindep : Pairwise ((· ⟂ᵢ[iidLaw] ·) on pairs) := fun i j hij =>
    (iIndepFun_infinitePi (P := fun _ : ℕ => stim) (X := fun _ x => (x, thr (e ⬝ᵥ x)))
      fun _ => measurable_pairFun).indepFun hij
  have hident : ∀ i, IdentDistrib (pairs i) (pairs 0) iidLaw iidLaw := fun i =>
    ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, by rw [law_pairs, law_pairs]⟩
  have hell : IsElliptical (iidLaw.map fun ω => (pairs 0 ω).1) := by
    rw [law_stimulus]
    exact ⟨1, by simp, stim, isSpherical_stim, by simp⟩
  have hthr0 : ∀ s, 0 ≤ thr s := fun s => by unfold thr; split_ifs <;> norm_num
  have hee : e ⬝ᵥ e = 1 := by simp [e, dotProduct]
  have hene : e ⬝ᵥ -e = -1 := by simp [e, dotProduct]
  have hmean : ∫ ω, thr (e ⬝ᵥ (pairs 0 ω).1) ∂iidLaw = 1 / 2 := by
    change ∫ ω, thr (e ⬝ᵥ ω 0) ∂iidLaw = 1 / 2
    rw [integral_P (fun x => thr (e ⬝ᵥ x)) (measurable_thr.comp measurable_dot)]
    norm_num [hee, hene, thr]
  have hgainv : ∫ ω, thr (e ⬝ᵥ (pairs 0 ω).1) * (e ⬝ᵥ (pairs 0 ω).1) ∂iidLaw = 1 / 2 := by
    change ∫ ω, thr (e ⬝ᵥ ω 0) * (e ⬝ᵥ ω 0) ∂iidLaw = 1 / 2
    rw [integral_P (fun x => thr (e ⬝ᵥ x) * (e ⬝ᵥ x))
      ((measurable_thr.comp measurable_dot).mul measurable_dot)]
    norm_num [hee, hene, thr]
  have hkSk : e ⬝ᵥ covMatrix (iidLaw.map fun ω => (pairs 0 ω).1) *ᵥ e = 1 := by
    rw [law_stimulus, covMatrix_stim, one_mulVec, hee]
  have h := tendsto_spikeTriggeredAverage iidLaw pairs hmeas hindep hident hell
    (fun i j => integrable_P (fun x => x i * x j)
      ((measurable_pi_apply i).mul (measurable_pi_apply j)))
    (fun ω => hthr0 _)
    (integrable_P (fun x => thr (e ⬝ᵥ x)) (measurable_thr.comp measurable_dot))
    (integrable_P (fun x => thr (e ⬝ᵥ x) * ‖x‖)
      ((measurable_thr.comp measurable_dot).mul measurable_norm))
    e thr measurable_thr hthr0
    (integrable_P (fun x => thr (e ⬝ᵥ x)) (measurable_thr.comp measurable_dot))
    (integrable_P (fun x => thr (e ⬝ᵥ x) * (e ⬝ᵥ x))
      ((measurable_thr.comp measurable_dot).mul measurable_dot))
    (fun _ _ _ => rfl) (by rw [hmean]; norm_num) (by rw [hkSk]; norm_num)
    (by rw [hgainv]; norm_num)
  rw [hmean, hgainv, hkSk, law_stimulus, covMatrix_stim, one_mulVec] at h
  simpa using h

end DomainsTest.Biology.Neuroscience.SpikeTriggeredAverageTendstoSpikeTriggeredAverage
