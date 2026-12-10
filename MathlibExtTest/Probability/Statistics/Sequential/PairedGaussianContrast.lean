/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.PairedGaussianContrast
public import Mathlib.Probability.Independence.ZeroOne

/-!
# Tests for the standardized paired contrast

Normalization and sign of the contrast on a concrete pair; the contrast at time $n + 1$ reads the
pair `ω n` and no other; the whole-pair filtration (both observations of the $(n+1)$-st pair are
measurable at time $n + 1$); the order of observations (for a positive variance the contrast at
time $n + 1$ is not measurable with respect to the first $n$ pairs); unit variance and the exact
conditional moment-generating function for a positive variance; and the main statements at
concrete parameters.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Statistics.Sequential.PairedGaussianContrast

/-! ### Normalization, sign and observation order -/

/-- With variance $v = 2$, so that $\sqrt{2v} = 2$, a first pair with control observation $1$
and treatment observation $5$ gives $D_1 = (5 - 1)/2 = 2$: treatment minus control, divided by
$\sqrt{2v}$. -/
theorem standardizedPairedContrast_two_one :
    standardizedPairedContrast 2 1 (fun _ ↦ ((1 : ℝ), (5 : ℝ))) = 2 := by
  have h : √(2 * ((2 : ℝ≥0) : ℝ)) = 2 := by
    rw [show 2 * ((2 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  change ((5 : ℝ) - 1) / √(2 * ((2 : ℝ≥0) : ℝ)) = 2
  rw [h]
  norm_num

/-- The contrast at time $n + 1$ reads the pair `ω n` only: changing any other pair leaves it
unchanged. -/
example (v : ℝ≥0) (n k : ℕ) (hk : k ≠ n) (ω : ℕ → ℝ × ℝ) (w : ℝ × ℝ) :
    standardizedPairedContrast v (n + 1) (Function.update ω k w) =
      standardizedPairedContrast v (n + 1) ω := by
  simp [Function.update_of_ne hk.symm]

/-! ### The whole-pair filtration -/

/-- At time $n + 1$ the filtration of the pairs makes the whole pair `ω n` measurable. -/
theorem measurable_pair_observationFiltration (n : ℕ) :
    Measurable[observationFiltration (ℝ × ℝ) (n + 1)] fun ω : ℕ → ℝ × ℝ ↦ ω n := by
  change Measurable[MeasurableSpace.pi.comap (range (n + 1)).restrict]
    fun ω : ℕ → ℝ × ℝ ↦ ω n
  exact (@measurable_pi_apply (range (n + 1)) (fun _ ↦ ℝ × ℝ) (fun _ ↦ inferInstance)
    ⟨n, mem_range.2 (Nat.lt_add_one n)⟩).comp (comap_measurable _)

/-- The control observation of the $(n+1)$-st pair is measurable at time $n + 1$. -/
example (n : ℕ) :
    Measurable[observationFiltration (ℝ × ℝ) (n + 1)] fun ω : ℕ → ℝ × ℝ ↦ (ω n).1 :=
  (measurable_pair_observationFiltration n).fst

/-- The treatment observation of the $(n+1)$-st pair is measurable at time $n + 1$. -/
example (n : ℕ) :
    Measurable[observationFiltration (ℝ × ℝ) (n + 1)] fun ω : ℕ → ℝ × ℝ ↦ (ω n).2 :=
  (measurable_pair_observationFiltration n).snd

/-- The contrast process is adapted to the filtration of the pairs. -/
example (v : ℝ≥0) :
    StronglyAdapted (observationFiltration (ℝ × ℝ)) (standardizedPairedContrast v) :=
  stronglyAdapted_standardizedPairedContrast v

/-- Observation order: for $v > 0$ the contrast $D_{n+1}$ is not measurable with respect to the
first $n$ pairs, so the conditional statement at time $n$ concerns a pair not yet observed. -/
theorem not_measurable_standardizedPairedContrast (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    ¬ Measurable[observationFiltration (ℝ × ℝ) n] (standardizedPairedContrast v (n + 1)) := by
  intro h
  have hDm : Measurable (standardizedPairedContrast v (n + 1)) :=
    measurable_standardizedPairedContrast v (n + 1)
  have hX := hasLaw_standardizedPairedContrast μ hv n
  have hind := indep_standardizedPairedContrast_observationFiltration μ v n
  have hA : IndepSet (standardizedPairedContrast v (n + 1) ⁻¹' Set.Iio 0)
      (standardizedPairedContrast v (n + 1) ⁻¹' Set.Iio 0) (pairedGaussianNullLaw μ v) :=
    hind.indepSet_of_measurableSet ⟨Set.Iio 0, measurableSet_Iio, rfl⟩ (h measurableSet_Iio)
  have hlaw : ∀ s : Set ℝ, MeasurableSet s →
      pairedGaussianNullLaw μ v (standardizedPairedContrast v (n + 1) ⁻¹' s) =
        gaussianReal 0 1 s := fun s hs ↦ by
    rw [← hX.map_eq, Measure.map_apply hDm hs]
  have hac := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  rcases measure_eq_zero_or_one_of_indepSet_self hA with h0 | h1
  · rw [hlaw _ measurableSet_Iio] at h0
    have h0' := hac h0
    simp at h0'
  · have hc : pairedGaussianNullLaw μ v (standardizedPairedContrast v (n + 1) ⁻¹' Set.Iio 0)ᶜ =
        0 := (prob_compl_eq_zero_iff (hDm measurableSet_Iio)).2 h1
    rw [← Set.preimage_compl, Set.compl_Iio, hlaw _ measurableSet_Ici] at hc
    have hc' := hac (measure_mono_null Set.Ioi_subset_Ici_self hc)
    simp at hc'

/-! ### Positive variance: normalization and exactness -/

/-- For $v > 0$ the contrast has variance $1$. -/
example (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) :
    Var[standardizedPairedContrast v (n + 1); pairedGaussianNullLaw μ v] = 1 := by
  calc Var[standardizedPairedContrast v (n + 1); pairedGaussianNullLaw μ v]
      = Var[id; (pairedGaussianNullLaw μ v).map (standardizedPairedContrast v (n + 1))] :=
        (variance_id_map (measurable_standardizedPairedContrast v (n + 1)).aemeasurable).symm
    _ = Var[id; gaussianReal 0 1] := by rw [(hasLaw_standardizedPairedContrast μ hv n).map_eq]
    _ = 1 := by rw [variance_id_gaussianReal, NNReal.coe_one]

/-- Exactness for $v > 0$: the conditional moment-generating function of $D_{n+1}$ given the
first $n$ pairs is $e^{t^2/2}$, the bound of variance proxy $1$. -/
example (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (n : ℕ) (t : ℝ) :
    (pairedGaussianNullLaw μ v)[fun ω ↦ exp (t * standardizedPairedContrast v (n + 1) ω) |
        observationFiltration (ℝ × ℝ) n] =ᵐ[pairedGaussianNullLaw μ v]
      fun _ ↦ exp (t ^ 2 / 2) :=
  condExp_exp_mul_standardizedPairedContrast μ hv n t

/-! ### The main statements at concrete parameters -/

/-- Common mean $3$ and common variance $2$: the first contrast is standard normal. -/
example :
    HasLaw (standardizedPairedContrast 2 1) (gaussianReal 0 1) (pairedGaussianNullLaw 3 2) :=
  hasLaw_standardizedPairedContrast 3 two_ne_zero 0

/-- Common mean $3$ and common variance $2$: the first contrast is conditionally sub-Gaussian with
variance proxy $1$ given the trivial $\sigma$-algebra $\mathcal{F}_0$. -/
example :
    HasCondSubgaussianMGF (observationFiltration (ℝ × ℝ) 0)
      ((observationFiltration (ℝ × ℝ)).le 0) (standardizedPairedContrast 2 1) 1
      (pairedGaussianNullLaw 3 2) :=
  hasCondSubgaussianMGF_standardizedPairedContrast 3 2 0

end MathlibExtTest.Probability.Statistics.Sequential.PairedGaussianContrast
