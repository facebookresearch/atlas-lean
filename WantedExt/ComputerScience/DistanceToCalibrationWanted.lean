/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

noncomputable section

namespace Cslib.MachineLearning.DistanceToCalibration

open MeasureTheory

universe u

/-- A measurable predictor is perfectly calibrated when its conditional label mean equals
its prediction almost surely. Labels in `Fin 2` represent zero and one. -/
def IsCalibrated {X : Type*} [MeasurableSpace X]
    (D : ProbabilityMeasure (X × Fin 2)) (g : X → unitInterval) : Prop :=
  Measurable g ∧
    (D : Measure (X × Fin 2))[fun z => (z.2.val : ℝ) |
      MeasurableSpace.comap (fun z : X × Fin 2 => g z.1) inferInstance]
      =ᵐ[(D : Measure (X × Fin 2))]
        fun z => (g z.1 : ℝ)

/-- The prediction-only joint law of a measurable predictor and its binary label. -/
def predictionLaw {X : Type*} [MeasurableSpace X]
    (D : ProbabilityMeasure (X × Fin 2)) (f : X → unitInterval) (_hf : Measurable f) :
    ProbabilityMeasure (unitInterval × Fin 2) :=
  D.map (fun z => (f z.1, z.2))

/-- True distance to calibration: the infimum of expected absolute changes over all
perfectly calibrated measurable predictors on the same feature space. -/
def distance {X : Type*} [MeasurableSpace X]
    (D : ProbabilityMeasure (X × Fin 2)) (f : X → unitInterval) (_hf : Measurable f) : ℝ :=
  sInf {r | ∃ g : X → unitInterval, IsCalibrated D g ∧
    r = ∫ z, |(f z.1 : ℝ) - (g z.1 : ℝ)| ∂(D : Measure (X × Fin 2))}

/-- Upper distance: only deterministic measurable post-processings of the prediction
are allowed. This is true distance on the feature space of prediction values. -/
def upperDistance (Γ : ProbabilityMeasure (unitInterval × Fin 2)) : ℝ :=
  distance Γ id measurable_id

/-- Lower distance: couplings of `(u, v, y)` retain the `(v, y)` law and have a
perfectly calibrated `(u, y)` marginal. The two predictions share the same label. -/
def lowerDistance (Γ : ProbabilityMeasure (unitInterval × Fin 2)) : ℝ :=
  sInf {r | ∃ π : ProbabilityMeasure (unitInterval × (unitInterval × Fin 2)),
    π.map Prod.snd = Γ ∧
    IsCalibrated (π.map (fun z => (z.1, z.2.2))) id ∧
    r = ∫ z, |(z.1 : ℝ) - (z.2.1 : ℝ)| ∂(π : Measure (unitInterval × (unitInterval × Fin 2)))}

/-- Expected calibration error is the expected absolute difference between the
conditional label mean given the prediction and the prediction itself. -/
def expectedCalibrationError {X : Type*} [MeasurableSpace X]
    (D : ProbabilityMeasure (X × Fin 2)) (f : X → unitInterval) (_hf : Measurable f) : ℝ :=
  ∫ z, |(D : Measure (X × Fin 2))[fun w => (w.2.val : ℝ) |
    MeasurableSpace.comap (fun w : X × Fin 2 => f w.1) inferInstance] z - (f z.1 : ℝ)|
    ∂(D : Measure (X × Fin 2))

/-- Distances for all realizations of a prediction-only law, allowing every measurable
feature space in an arbitrary universe. -/
def realizationDistances (Γ : ProbabilityMeasure (unitInterval × Fin 2)) : Set ℝ :=
  {r | ∃ (X : Type u) (mX : MeasurableSpace X),
    letI := mX
    ∃ (D : ProbabilityMeasure (X × Fin 2)) (f : X → unitInterval) (hf : Measurable f),
      predictionLaw D f hf = Γ ∧ distance D f hf = r}

/-- Distance to calibration and its prediction-only variants. For any joint probability
law `Γ` of a prediction in `[0, 1]` and a binary label, the lower and upper distances are,
respectively, the infimum and supremum of true distance over all realizations inducing `Γ`.
The definitions above also specify perfect calibration and expected calibration error.

Predictors and deterministic post-processings are measurable; feature spaces are arbitrary
measurable spaces, not necessarily finite. Probability normalization, bounded binary labels,
and measurability ensure that conditional expectation uses an integrable label and a valid
conditioning sigma-algebra. Constant predictors at the label mean make the feasible families
nonempty, and the absolute-change costs lie in `[0, 1]`.

Source: J. Błasiok, P. Gopalan, L. Hu, and P. Nakkiran,
*A Unifying Theory of Distance from Calibration*, STOC 2023, arXiv:2211.16886. -/
theorem_wanted distance_extrema (Γ : ProbabilityMeasure (unitInterval × Fin 2)) :
  lowerDistance Γ = sInf (realizationDistances.{u} Γ) ∧
    upperDistance Γ = sSup (realizationDistances.{u} Γ)

end Cslib.MachineLearning.DistanceToCalibration

end
