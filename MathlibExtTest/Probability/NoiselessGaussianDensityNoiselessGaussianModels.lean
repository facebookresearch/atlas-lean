/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.NoiselessGaussianDensityNoiselessGaussianModels
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.NormNum

/-!
# Tests for noiseless Gaussian models

These examples use positive signal and row dimensions, a joint law coupling messages with
opposite rows, and an atom on the boundary of a closed cube. They derive two-dimensional ball
and Gaussian averages, compare the finite-limit and fallback branches, and separate the
singular density conventions and almost-everywhere comparison laws. Each example uses
`WantedExt.Probability.NoiselessGaussianDensity.noiselessGaussianModels`.

## References

* OpenAI math benchmark, revision `3344da59991ed94f9ba711217b29c1d760badfa6`,
  `GaussianReplacement.lean` (rectangular averages, lines 32–41; actual experiment,
  observation, and aligned rows, lines 105–107, 114–117 and 220–222),
  `MemoryPrecision.lean` (reference measure, projection, and Gaussian regularization, lines
  163–219 and 255–278), `PosteriorReplicas.lean` (lines 14–33), and `ProjectionMoments.lean`
  (Euclidean-ball lower density, lines 324–343).
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Topology BigOperators

namespace MathlibExtTest.Probability.NoiselessGaussianDensityNoiselessGaussianModels

open MathlibExt.Probability.NoiselessGaussianDensity
open MathlibExt.Probability.SubsphereRegression (Signal Rows rowLabels)
open MathlibExt.Probability.SubsphereRegression.FixedStream (rowsLaw)
open WantedExt.Probability.NoiselessGaussianDensity (noiselessGaussianModels)

example (s : Signal 2) :
    let A : Rows 2 2 := fun _ => s.val
    let B : Rows 2 2 := fun _ => -s.val
    let P := Measure.dirac ((s, true), A) + Measure.dirac ((s, false), B)
    observationLaw P =
        Measure.dirac ((A, true), rowLabels A s.val) +
          Measure.dirac ((B, false), rowLabels B s.val) ∧
      (freshExtension P 1).fst = P ∧
      observationLaw (appendRows P 1) =
        (P.prod (rowsLaw (Space 2) 1)).map (fun p => observe (joinRows p)) := by
  dsimp only
  let A : Rows 2 2 := fun _ => s.val
  let B : Rows 2 2 := fun _ => -s.val
  let P := Measure.dirac ((s, true), A) + Measure.dirac ((s, false), B)
  have h := noiselessGaussianModels 2 2 1 Bool P (Measure.dirac s)
    (Measure.dirac s.val) A (rowLabels A s.val) (rowMap A s.val)
  rcases h with ⟨_, _, _, _, hmarg, _, _, _, hobs, happend, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _⟩
  refine ⟨?_, hmarg, happend⟩
  rw [hobs, Measure.map_add _ _ measurable_observe,
    Measure.map_dirac, Measure.map_dirac]
  rfl

example (s : Signal 2) :
    let A : Rows 1 2 := fun _ => s.val
    let C : Rows 2 2 := fun i => if i = 0 then 2 • s.val else -s.val
    let p : Experiment 2 1 Bool × Rows 2 2 := (((s, true), A), C)
    (joinRows p).1 = (s, true) ∧
      (joinRows p).2 (Fin.castAdd 2 0) = s.val ∧
      (joinRows p).2 (Fin.natAdd 1 0) = 2 • s.val ∧
      (joinRows p).2 (Fin.natAdd 1 1) = -s.val := by
  dsimp only
  let A : Rows 1 2 := fun _ => s.val
  let C : Rows 2 2 := fun i => if i = 0 then 2 • s.val else -s.val
  let p : Experiment 2 1 Bool × Rows 2 2 := (((s, true), A), C)
  have h := noiselessGaussianModels 2 1 2 Bool (Measure.dirac ((s, true), A))
    (Measure.dirac s) (Measure.dirac s.val) A (rowLabels A s.val) (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, hjoin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  change (joinRows p).1 = (s, true) ∧
    (joinRows p).2 (Fin.castAdd 2 0) = s.val ∧
    (joinRows p).2 (Fin.natAdd 1 0) = 2 • s.val ∧
    (joinRows p).2 (Fin.natAdd 1 1) = -s.val
  rw [hjoin p]
  simp only [p, Fin.append_left, Fin.append_right]
  simp [A, C]

example (s : Signal 2) (A : Rows 2 2) :
    independentRowLabelLaw (Measure.dirac s.val) 2 Set.univ = 1 ∧
      rowLabelReference 2 2
        (Set.univ ×ˢ Metric.closedBall (0 : Labels 2) 1) = 4 := by
  have h := noiselessGaussianModels 2 2 1 Bool (Measure.dirac ((s, true), A))
    (Measure.dirac s) (Measure.dirac s.val) A (rowLabels A s.val) (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, hindependent, hreference,
    _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  constructor
  · rw [hindependent, Measure.map_apply _ MeasurableSet.univ]
    · simp
    · exact measurable_fst.prodMk
        (MathlibExt.Probability.SubsphereRegression.measurable_rowLabels)
  · rw [hreference, Measure.prod_prod, measure_univ,
      Real.volume_pi_closedBall _ (by norm_num)]
    norm_num

example (s : Signal 2) (A : Rows 2 2) (ρ : Measure (Signal 2)) :
    labelLaw ρ A Subtype.val = labelLaw (ρ.map Subtype.val) A id := by
  have h := noiselessGaussianModels 2 2 1 Bool (Measure.dirac ((s, true), A))
    ρ (ρ.map Subtype.val) A (rowLabels A s.val) (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsignal, hambient,
    _, _, _, _, _, _, _, _, _, _, _⟩
  rw [hsignal, hambient, Measure.map_map _ measurable_subtype_coe]
  · rfl
  · exact MathlibExt.Probability.SubsphereRegression.measurable_rowLabels.comp
      (measurable_const.prodMk measurable_id)

example (s : Signal 2) (A : Rows 2 2) :
    cubeAverage (Measure.dirac s) A (fun i => rowLabels A s.val i + 1 / 2) (1 / 2) = 1 := by
  have h := noiselessGaussianModels 2 2 1 Bool (Measure.dirac ((s, true), A))
    (Measure.dirac s) (Measure.dirac s.val) A
    (fun i => rowLabels A s.val i + 1 / 2) (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcube, _, _, _, _, _, _, _, _, _, _⟩
  rw [hcube (1 / 2) (by norm_num)]
  norm_num

example (s : Signal 2) (A : Rows 2 2) :
    ballAverage (Measure.dirac s.val) A (rowMap A s.val) 1 =
      (ENNReal.ofReal Real.pi)⁻¹ := by
  have h := noiselessGaussianModels 2 2 1 Bool (Measure.dirac ((s, true), A))
    (Measure.dirac s) (Measure.dirac s.val) A (rowLabels A s.val) (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hball, _, _, _, _, _, _⟩
  rw [hball 1 (by norm_num), Measure.map_dirac,
    Measure.dirac_apply_of_mem (Metric.mem_closedBall_self (by norm_num)),
    EuclideanSpace.volume_closedBall_fin_two]
  simp

example (s : Signal 2) (A : Rows 2 2) :
    gaussianRegularization (Measure.dirac s.val) A (rowLabels A s.val) 1 =
      gaussianPDFReal 0 (1 : NNReal) 0 ^ 2 := by
  have h := noiselessGaussianModels 2 2 1 Bool (Measure.dirac ((s, true), A))
    (Measure.dirac s) (Measure.dirac s.val) A (rowLabels A s.val) (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgaussian, _, _, _, _⟩
  rw [hgaussian 1 (by norm_num), integral_dirac]
  have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : NNReal) = 1 := by
    ext
    norm_num
  change (∏ i : Fin 2, gaussianPDFReal 0 (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : NNReal)
    (rowLabels A s.val i - rowLabels A s.val i)) = _
  rw [hv]
  simp only [sub_self, Fin.prod_univ_two, pow_two]
  rfl

example (s : Signal 2) (A : Rows 2 2) (ρ : Measure (Signal 2))
    (μ : Measure (Space 2)) (y : Labels 2)
    (hc : Tendsto (fun j : ℕ => (cubeAverage ρ A y (1 / (j : ℝ))).toReal)
      atTop (𝓝 7))
    (hg : Tendsto (fun j : ℕ => gaussianRegularization μ A y (1 / (j : ℝ)))
      atTop (𝓝 7)) :
    exactCubeDensity ρ A y ≠ 0 ∧ pointwiseGaussianDensity μ A y ≠ 0 := by
  have h := noiselessGaussianModels 2 2 1 Bool (Measure.dirac ((s, true), A))
    ρ μ A y (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hcubeLimit, _, _, _, _, _, hgaussianLimit, _, _, _⟩
  rw [hcubeLimit 7 hc, hgaussianLimit 7 hg]
  norm_num

example (s : Signal 2) (A : Rows 2 2) (ρ : Measure (Signal 2))
    (μ : Measure (Space 2)) (y : Labels 2)
    (hc : ¬ ∃ L : ℝ, Tendsto (fun j : ℕ =>
      (cubeAverage ρ A y (1 / (j : ℝ))).toReal) atTop (𝓝 L))
    (hg : ¬ ∃ L : ℝ, Tendsto (fun j : ℕ =>
      gaussianRegularization μ A y (1 / (j : ℝ))) atTop (𝓝 L)) :
    exactCubeDensity ρ A y = ENNReal.ofReal (pointwiseGaussianDensity μ A y) := by
  have h := noiselessGaussianModels 2 2 1 Bool (Measure.dirac ((s, true), A))
    ρ μ A y (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hcubeFallback, _, _, _, _, _, hgaussianFallback, _, _⟩
  rw [hcubeFallback hc, hgaussianFallback hg, ENNReal.ofReal_zero]

example (s : Signal 2) (A : Rows 2 2) :
    ∃ (t : Signal 1) (B : Rows 1 1),
      exactCubeDensity (Measure.dirac t) B (rowLabels B t.val) ≠
          lowerBallDensity (Measure.dirac t.val) B (WithLp.toLp 2 (rowLabels B t.val)) ∧
        ENNReal.ofReal (pointwiseGaussianDensity (Measure.dirac t.val) B
          (rowLabels B t.val)) ≠
            lowerBallDensity (Measure.dirac t.val) B (WithLp.toLp 2 (rowLabels B t.val)) := by
  have h := noiselessGaussianModels 2 2 1 Bool (Measure.dirac ((s, true), A))
    (Measure.dirac s) (Measure.dirac s.val) A (rowLabels A s.val) (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hatom, _⟩
  obtain ⟨t, B, hc, hb, hg⟩ := hatom
  refine ⟨t, B, ?_⟩
  simp [hc, hb, hg]

example (s : Signal 2) (A : Rows 2 2) :
    ∃ (ν : Measure (Labels 1)) (f g : Labels 1 → ℝ≥0∞),
      ν.MutuallySingular volume ∧ (volume : Measure (Labels 1)) {x | f x ≠ g x} = 0 ∧
        ν {x | f x ≠ g x} ≠ 0 := by
  have h := noiselessGaussianModels 2 2 1 Bool (Measure.dirac ((s, true), A))
    (Measure.dirac s) (Measure.dirac s.val) A (rowLabels A s.val) (rowMap A s.val)
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsingular⟩
  obtain ⟨ν, f, g, hsing, hvol, hν⟩ := hsingular
  exact ⟨ν, f, g, hsing, ae_iff.mp hvol, fun hz => hν (ae_iff.mpr hz)⟩

end MathlibExtTest.Probability.NoiselessGaussianDensityNoiselessGaussianModels
