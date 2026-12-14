/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.TimeSeries.Cointegration
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tests for integrated processes and cointegration

Concrete consumers of `MathlibExt.Probability.TimeSeries.Cointegration`: the coordinate
projections of i.i.d. standard Gaussians are a non-vacuous `I(0)` witness (white noise,
`Ψ_0 = id`, every other `Ψ_j = 0`); a deterministic constant process has zero `totalVariance`
at every time; a 2-dimensional process with that white noise as its first coordinate and `0`
as its second has `(1, 0)` as a cointegrating vector; and `cointegratingRank`,
`IsCointegratingMatrix` compute correctly once the cointegrating-vector set is known.

Not tested: a genuine `I(1)` (nonstationary) witness, such as a random walk. Proving its
variance grows with `t` needs more than a definitions file's non-vacuity checks (the
first-difference `I(0)` representation itself is exercised in A below).

## i. Overview

These are elaboration and non-vacuity checks, not new results.

## ii. Key results

No new definitions or results are introduced here.

## iii. Table of contents

- A. A white-noise `I(0)` witness
- B. `totalVariance` of a constant process
- C. A cointegrating vector
- D. `cointegratingRank` and `IsCointegratingMatrix` from a known cointegrating-vector set

## iv. References

- `MathlibExt.Probability.TimeSeries.Cointegration`
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

open MathlibExt.Probability.TimeSeries.Cointegration

/-! ## A. A white-noise `I(0)` witness -/

/-- The coordinate projections of i.i.d. standard Gaussians, `ε s ω = ω s`. -/
noncomputable def whiteNoise : ℤ → (ℤ → ℝ) → ℝ := fun s ω => ω s

/-- The probability measure making `whiteNoise`'s coordinates i.i.d. standard Gaussian. -/
noncomputable def whiteNoiseMeasure : Measure (ℤ → ℝ) :=
  Measure.infinitePi (fun _ : ℤ => gaussianReal 0 1)

/-- `whiteNoise` itself, with the trivial representation `Ψ_0 = id`, every other `Ψ_j = 0`,
satisfies `IsI0`: it is literally its own lag-`0` moving-average term. -/
private lemma whiteNoise_isI0 : IsI0 whiteNoise whiteNoiseMeasure := by
  refine ⟨0, fun j => if j = 0 then ContinuousLinearMap.id ℝ ℝ else 0, whiteNoise, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  · intro t
    have hφt : AEMeasurable (whiteNoise t) whiteNoiseMeasure :=
      (measurable_pi_apply t).aemeasurable
    have hφ0 : AEMeasurable (whiteNoise 0) whiteNoiseMeasure :=
      (measurable_pi_apply 0).aemeasurable
    have et : Measure.map (whiteNoise t) whiteNoiseMeasure = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval _ t
    have e0 : Measure.map (whiteNoise 0) whiteNoiseMeasure = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval _ 0
    exact ⟨hφt, hφ0, et.trans e0.symm⟩
  · have h1 : MemLp id ((2 : NNReal) : ℝ≥0∞) (gaussianReal 0 1) := memLp_id_gaussianReal 2
    have hmp : MeasurePreserving (Function.eval (0 : ℤ)) whiteNoiseMeasure (gaussianReal 0 1) :=
      measurePreserving_eval_infinitePi _ 0
    have h2 := h1.comp_measurePreserving hmp
    exact h2
  · have hφ : AEMeasurable (whiteNoise 0) whiteNoiseMeasure :=
      (measurable_pi_apply 0).aemeasurable
    have hmap0 : Measure.map (whiteNoise 0) whiteNoiseMeasure = gaussianReal 0 1 :=
      Measure.infinitePi_map_eval _ 0
    have heq := integral_map hφ aestronglyMeasurable_id
    rw [hmap0] at heq
    have hgauss : (∫ y, id y ∂(gaussianReal 0 1)) = (0 : ℝ) := integral_id_gaussianReal
    exact heq.symm.trans hgauss
  · have h : (fun j : ℕ =>
        (j : ℝ) * ‖(if j = 0 then ContinuousLinearMap.id ℝ ℝ else (0 : ℝ →L[ℝ] ℝ))‖)
        = fun _ => 0 := by
      funext j
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · simp [hj]
    rw [h]
    exact summable_zero
  · have h : (∑' j : ℕ, (if j = 0 then ContinuousLinearMap.id ℝ ℝ else (0 : ℝ →L[ℝ] ℝ)))
        = ContinuousLinearMap.id ℝ ℝ := by
      rw [tsum_eq_single 0]
      · simp
      · intro j hj
        simp [hj]
    rw [h]
    intro hc
    have := DFunLike.congr_fun hc (1 : ℝ)
    simp at this
  · intro t
    have h : (fun ω : ℤ → ℝ =>
        (0 : ℝ) + ∑' j : ℕ, (if j = 0 then ContinuousLinearMap.id ℝ ℝ else (0 : ℝ →L[ℝ] ℝ))
          (whiteNoise (t - (j : ℤ)) ω)) = whiteNoise t := by
      funext ω
      rw [tsum_eq_single 0]
      · simp [whiteNoise]
      · intro j hj
        simp [hj]
    exact Filter.Eventually.of_forall fun ω => congrFun h ω |>.symm

/-! ## B. `totalVariance` of a constant process -/

/-- A constant process has zero `totalVariance` at every time, on any probability measure. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℤ) :
    totalVariance (fun _ : ℤ => fun _ : Ω => (0 : ℝ)) μ t = 0 := by
  simp [totalVariance]

/-! ## C. A cointegrating vector -/

/-- The `2`-dimensional process whose first coordinate is `whiteNoise` and whose second
coordinate is identically `0`. -/
noncomputable def pairProcess : ℤ → (ℤ → ℝ) → (Fin 2 → ℝ) :=
  fun t ω => ![whiteNoise t ω, 0]

/-- `β = (1, 0)` is a cointegrating vector of `pairProcess`: `β^T (pairProcess t) = whiteNoise t`,
which is `I(0)` by the part A witness. -/
example : (![1, 0] : Fin 2 → ℝ) ∈ cointegratingVectors pairProcess whiteNoiseMeasure := by
  have heq : (fun t ω => ∑ i, (![1, 0] : Fin 2 → ℝ) i * pairProcess t ω i) = whiteNoise := by
    funext t ω
    simp [pairProcess, Fin.sum_univ_two]
  rw [cointegratingVectors, Set.mem_ofPred_eq, heq]
  exact whiteNoise_isI0

/-! ## D. `cointegratingRank` and `IsCointegratingMatrix` from a known cointegrating-vector
set -/

/-- If the cointegrating-vector set is everything, the cointegrating rank is `p`. -/
example {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω)
    (h : cointegratingVectors X μ = Set.univ) :
    cointegratingRank X μ = p := by
  rw [cointegratingRank, h, Submodule.span_univ, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- If the cointegrating-vector set is everything, the identity matrix is a cointegrating
matrix. -/
example {Ω : Type*} [MeasurableSpace Ω] {p : ℕ} (X : ℤ → Ω → (Fin p → ℝ)) (μ : Measure Ω)
    (h : cointegratingVectors X μ = Set.univ) :
    IsCointegratingMatrix X μ (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hcol : (fun j : Fin p => fun i : Fin p => (1 : Matrix (Fin p) (Fin p) ℝ) i j)
      = ⇑(Pi.basisFun ℝ (Fin p)) := by
    funext j
    rw [Pi.basisFun_apply]
    funext i
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [IsCointegratingMatrix, hcol]
  refine ⟨(Pi.basisFun ℝ (Fin p)).linearIndependent, ?_⟩
  rw [h, Submodule.span_univ, (Pi.basisFun ℝ (Fin p)).span_eq]
