/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Gaussian threshold probabilities for a fixed raster history

For fixed means and positive standard deviations, thresholding independent Gaussian
coordinates gives a strictly positive, normalized mass on binary patterns. This is a law
for endpoint thresholds; it does not identify an endpoint event with a first passage.
The leak-only specialization also distinguishes dependence on a given past from the
assertion that the transition must distinguish arbitrarily remote pasts.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace Neuroscience.GIF

/-- For a real standardized threshold `x`, the Gaussian spike tail `π(x)` is the standard
normal mass of `[x, ∞)`.

Sources: B. Cessac, *Statistics of spike trains in conductance-based neural networks:
Rigorous results*, J. Math. Neurosci. 1:8 (2011), Eq. (50), doi:10.1186/2190-8567-1-8. -/
noncomputable def spikeTail (x : ℝ) : ℝ := (gaussianReal 0 1).real (Ici x)

/-- For every real `x`, `π(x)` is the integral of `exp(-u²/2)` from `x` to infinity,
multiplied by `1/√(2π)`.

Sources: B. Cessac, *Statistics of spike trains in conductance-based neural networks:
Rigorous results*, J. Math. Neurosci. 1:8 (2011), Eq. (50), doi:10.1186/2190-8567-1-8. -/
theorem spikeTail_eq_integral (x : ℝ) :
    spikeTail x = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in Ici x, Real.exp (-u ^ 2 / 2) := by
  rw [spikeTail, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, integral_const_mul]

private theorem lowerTail_eq (x : ℝ) : (gaussianReal 0 1).real (Iio x) = 1 - spikeTail x := by
  simpa only [compl_Ici, probReal_univ, spikeTail] using
    (measureReal_compl (μ := gaussianReal 0 1) (s := Ici x) measurableSet_Ici)

private theorem normalMass_pos {s : Set ℝ} (hs : volume s ≠ 0) :
    0 < (gaussianReal 0 1).real s :=
  ENNReal.toReal_pos (fun h ↦ hs (gaussianReal_absolutelyContinuous' 0 one_ne_zero h))
    (measure_ne_top _ _)

/-- For finitely many neurons, standardized thresholds `x`, and a Boolean pattern `b`,
the mass in the Gaussian endpoint model is the product of `π(xᵢ)` over spikes and
`1 - π(xᵢ)` over silences. An empty set of neurons gives the empty product, one.

Sources: B. Cessac, *Statistics of spike trains in conductance-based neural networks:
Rigorous results*, J. Math. Neurosci. 1:8 (2011), Eqs. (47)–(50), doi:10.1186/2190-8567-1-8. -/
noncomputable def patternMass {ι : Type*} [Fintype ι] (x : ι → ℝ) (b : ι → Bool) : ℝ :=
  ∏ i, if b i then spikeTail (x i) else 1 - spikeTail (x i)

private theorem toReal_finprod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∏ i ∈ s, f i).toReal = ∏ i ∈ s, (f i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ENNReal.toReal_mul, ih]

/-- Let `ι` be a finite set of neurons, `θ` a real threshold, and `mᵢ, sᵢ` fixed real
parameters with all `sᵢ > 0`. Under independent standard normal draws `zᵢ`, the probability
that `mᵢ + sᵢ zᵢ ≥ θ` holds exactly for the true bits of the pattern `b` is its product
mass at thresholds `(θ - mᵢ)/sᵢ`. Equality with the threshold counts as a spike.

Sources: B. Cessac, *Statistics of spike trains in conductance-based neural networks:
Rigorous results*, J. Math. Neurosci. 1:8 (2011), Prop. 8, Eqs. (47)–(50),
doi:10.1186/2190-8567-1-8. -/
theorem threshold_pattern {ι : Type*} [Fintype ι] (θ : ℝ) (m s : ι → ℝ)
    (hs : ∀ i, 0 < s i) (b : ι → Bool) :
    (Measure.pi (fun _ : ι ↦ gaussianReal 0 1)).real
      {z | ∀ i, (θ ≤ m i + s i * z i ↔ b i = true)} =
        patternMass (fun i ↦ (θ - m i) / s i) b := by
  classical
  let x := fun i ↦ (θ - m i) / s i
  let A := fun i ↦ if b i then Ici (x i) else Iio (x i)
  have hA : {z : ι → ℝ | ∀ i, (θ ≤ m i + s i * z i ↔ b i = true)} = univ.pi A := by
    ext z
    rw [mem_setOf_eq, mem_univ_pi]
    apply forall_congr'
    intro i
    have h : θ ≤ m i + s i * z i ↔ x i ≤ z i := by
      rw [show x i = (θ - m i) / s i from rfl, div_le_iff₀ (hs i), mul_comm (z i)]
      constructor <;> intro h <;> linarith
    cases hb : b i <;> simp [A, hb, h]
  rw [hA, measureReal_def, Measure.pi_pi, toReal_finprod]
  apply Finset.prod_congr rfl
  intro i _
  cases hb : b i
  · simpa only [A, hb, Bool.false_eq_true, if_false, x, measureReal_def] using lowerTail_eq (x i)
  · simp [A, hb, spikeTail, measureReal_def, x]

/-- For a finite set of neurons and arbitrary real standardized thresholds `x`, every
Boolean pattern has strictly positive Gaussian threshold mass and the sum over all
patterns is one. This includes the unique pattern on the empty set of neurons.

Sources: B. Cessac, *Statistics of spike trains in conductance-based neural networks:
Rigorous results*, J. Math. Neurosci. 1:8 (2011), Eq. (48) and §7.3, Definition 3,
doi:10.1186/2190-8567-1-8. -/
theorem patternMass_pos_sum_one {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∀ b, 0 < patternMass x b) ∧ (∑ b, patternMass x b) = 1 := by
  classical
  constructor
  · intro b
    apply Finset.prod_pos
    intro i _
    cases hb : b i
    · simpa only [Bool.false_eq_true, if_false, ← lowerTail_eq] using
        (normalMass_pos (s := Iio (x i)) (by simp [Real.volume_Iio]))
    · simpa only [if_true, spikeTail] using
        (normalMass_pos (s := Ici (x i)) (by simp [Real.volume_Ici]))
  · unfold patternMass
    rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b then spikeTail (x i) else 1 - spikeTail (x i))]
    simp [Fintype.sum_bool]

/-- In a neuron with `C = σ_B = 2`, `g_L = σ_R = 1` and no synapses, the variance at
time zero after a reset of age `d ≥ 0` is `exp(-d/2)² + ∫_{-d}^0 exp(u/2)² du`.
With no previous reset (`none`), only the integral from minus infinity remains.

Sources: B. Cessac, *Statistics of spike trains in conductance-based neural networks:
Rigorous results*, J. Math. Neurosci. 1:8 (2011), Eqs. (19), (27), §5.4,
doi:10.1186/2190-8567-1-8; specialization derived here. -/
noncomputable def leakResetVariance : Option ℝ≥0 → ℝ
  | some d => Real.exp (-(d : ℝ) / 2) ^ 2 + ∫ u in -(d : ℝ)..0, Real.exp (u / 2) ^ 2
  | none => ∫ u in Iic (0 : ℝ), Real.exp (u / 2) ^ 2

/-- With no synapses, `C = σ_B = 2` and `g_L = σ_R = 1`, the variance is one for every
nonnegative age since reset, including age zero, and also if there was no past reset.

Sources: B. Cessac, *Statistics of spike trains in conductance-based neural networks:
Rigorous results*, J. Math. Neurosci. 1:8 (2011), Eqs. (19), (27), §5.4,
doi:10.1186/2190-8567-1-8; identity derived here. -/
theorem leakResetVariance_eq_one (age : Option ℝ≥0) : leakResetVariance age = 1 := by
  have h (u : ℝ) : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add]
    congr 1 <;> ring
  cases age with
  | none => simpa only [leakResetVariance, h] using integral_exp_Iic_zero
  | some d => simp [leakResetVariance, h, integral_exp]

/-- In the leak-only specialization `C = σ_B = 2`, `g_L = σ_R = 1`, with zero
deterministic current (`i_ext = -g_L E_L`) and centered reset, the Gaussian endpoint
formula at any real threshold `θ` assigns every Boolean pattern `b` on any finite
population the same mass as standard normal thresholding, for every vector of last reset
ages (including absent resets). In particular the formula needs no past spikes in this case.

Sources: B. Cessac, *Statistics of spike trains in conductance-based neural networks:
Rigorous results*, J. Math. Neurosci. 1:8 (2011), Eqs. (17)–(19), (27), (47)–(50),
doi:10.1186/2190-8567-1-8; specialization derived here. -/
theorem leak_pattern_independent_of_age {ι : Type*} [Fintype ι] (θ : ℝ)
    (age : ι → Option ℝ≥0) (b : ι → Bool) :
    patternMass (fun i ↦ (θ - 0) / Real.sqrt (leakResetVariance (age i))) b =
      patternMass (fun _ ↦ θ) b := by
  simp [leakResetVariance_eq_one]

end Neuroscience.GIF
