/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-!
# Parametric neural tuning curves and population encoding model

Population tuning models of `N ≥ 1` neurons over an open stimulus set `Θ ⊆ ℝᴰ` or over the
circle `Real.Angle`: positive `C¹` tuning curves with a response law, of counts with means
`T * fᵢ(s)` or of rates with means `fᵢ(s)`, for each stimulus (`CountResponseLaw`,
`RateResponseLaw`, `PopulationResponseLaw`, `EuclideanPopulationTuningModel`,
`CirclePopulationTuningModel`), and the Gaussian and cosine tuning families
(`gaussianTuning`, `cosineTuning`).

## Main definitions

* `WantedExt.Biology.ParametricNeuralTuningWanted.parametric_neural_tuning_models` builds the
  Gaussian population tuning model on `Θ` and the cosine population tuning model on the
  circle, each with its supplied response law. The construction proves that the Gaussian curves
  are `C¹` and positive on `Θ`, and that the cosine curves are positive and `C¹` along
  `ℝ → Real.Angle`, with values at least `r₀ - r₁ > 0`; these proofs are derived here.

The definitions keep the names they had as wanted declarations.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience* (MIT Press, 2001),
Chapter 3, §3.3, https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/;
L. F. Abbott and P. Dayan, "The effect of correlated variability on the accuracy of a
population code", *Neural Computation* 11(1) (1999), 91–101,
https://doi.org/10.1162/089976699300016827.
-/

@[expose] public section

namespace WantedExt.Biology.ParametricNeuralTuningWanted

open MeasureTheory

/-- Count response laws for tuning curves `f` over exposure `T`: for each stimulus `s`,
`law s` is a probability measure on count vectors `Fin N → ℕ` under which every
coordinate `r i` is integrable with mean `T * f s i`. -/
structure CountResponseLaw (S : Type*) (N : ℕ) (T : ℝ) (f : S → Fin N → ℝ) where
  law : S → Measure (Fin N → ℕ)
  probability : ∀ s, IsProbabilityMeasure (law s)
  integrable : ∀ s i, Integrable (fun r : Fin N → ℕ => (r i : ℝ)) (law s)
  mean : ∀ s i, (∫ r : Fin N → ℕ, (r i : ℝ) ∂law s) = T * f s i

/-- Rate response laws for tuning curves `f`: for each stimulus `s`, `law s` is a
probability measure on rate vectors `Fin N → ℝ` under which every coordinate `r i` is
integrable with mean `f s i`. -/
structure RateResponseLaw (S : Type*) (N : ℕ) (f : S → Fin N → ℝ) where
  law : S → Measure (Fin N → ℝ)
  probability : ∀ s, IsProbabilityMeasure (law s)
  integrable : ∀ s i, Integrable (fun r : Fin N → ℝ => r i) (law s)
  mean : ∀ s i, (∫ r : Fin N → ℝ, r i ∂law s) = f s i

/-- A population response law for tuning curves `f` and exposure `T`: either a count
response law (count means `T * f s i`) or a rate response law (rate means `f s i`). -/
def PopulationResponseLaw (S : Type*) (N : ℕ) (T : ℝ) (f : S → Fin N → ℝ) :=
  CountResponseLaw S N T f ⊕ RateResponseLaw S N f

/-- A differentiable population tuning model on an open stimulus set `Θ ⊆ ℝᴰ`: `D ≥ 1`,
`N ≥ 1`, `Θ` open, exposure `T > 0`, each tuning function `s ↦ f s i` is `C¹` on `Θ` and
strictly positive at every point of `Θ`, and a population response law (counts with means
`T * f s i` or rates with means `f s i`) is given for each `s ∈ Θ`. The tuning functions
are represented on the ambient space and restricted to `Θ`; their values outside `Θ` are
unrestricted. -/
structure EuclideanPopulationTuningModel (D N : ℕ)
    (Θ : Set (EuclideanSpace ℝ (Fin D))) (T : ℝ)
    (f : EuclideanSpace ℝ (Fin D) → Fin N → ℝ) where
  dimension_pos : 1 ≤ D
  population_pos : 1 ≤ N
  domain_open : IsOpen Θ
  exposure_pos : 0 < T
  regularity : ∀ i, ContDiffOn ℝ 1 (fun s => f s i) Θ
  positive : ∀ s ∈ Θ, ∀ i, 0 < f s i
  response : PopulationResponseLaw Θ N T (fun s => f s.val)

/-- A differentiable population tuning model on the circle `ℝ / (2 * π)ℤ` (`Real.Angle`):
`N ≥ 1`, exposure `T > 0`, every tuning curve `f · i` is strictly positive and `C¹`, and a
population response law (counts with means `T * f s i` or rates with means `f s i`) is
given for each angle `s`. `C¹` regularity means that each tuning curve pulled back along
`ℝ → Real.Angle` is `C¹`. -/
structure CirclePopulationTuningModel (N : ℕ) (T : ℝ)
    (f : Real.Angle → Fin N → ℝ) where
  population_pos : 1 ≤ N
  exposure_pos : 0 < T
  regularity : ∀ i, ContDiff ℝ 1 (fun θ : ℝ => f (θ : Real.Angle) i)
  positive : ∀ θ i, 0 < f θ i
  response : PopulationResponseLaw Real.Angle N T f

/-- Gaussian tuning `gaussianTuning D N F σ c s i = F * Real.exp (-‖s - c i‖ ^ 2 / (2 * σ ^ 2))`
with the Euclidean norm, preferred stimuli `c`, peak rate `F`, and width `σ`. -/
noncomputable def gaussianTuning (D N : ℕ) (F σ : ℝ)
    (c : Fin N → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin D)) (i : Fin N) : ℝ :=
  F * Real.exp (-‖s - c i‖ ^ 2 / (2 * σ ^ 2))

/-- Cosine directional tuning `cosineTuning N r₀ r₁ θ s i = r₀ + r₁ * cos (s - θ i)` on
`Real.Angle` (with `θ i` read as an angle), baseline `r₀`, modulation `r₁`, and preferred
directions `θ`. -/
noncomputable def cosineTuning (N : ℕ) (r₀ r₁ : ℝ) (θ : Fin N → ℝ)
    (s : Real.Angle) (i : Fin N) : ℝ :=
  r₀ + r₁ * (s - (θ i : Real.Angle)).cos

/-- **Parametric neural tuning curves and population encoding model.**
The model records above specify `N ≥ 1` positive `C¹` tuning curves on an open subset of
`ℝᴰ`, `D ≥ 1`, or on the circle, an exposure `T > 0`, and a conditional probability law
whose coordinate expectations are `T * fᵢ(s)` for counts or `fᵢ(s)` for rates.
Coordinate integrability is required to express finite expectations. The law is a family
indexed by stimuli; no joint measurability in the stimulus, Poisson assumption, or
conditional independence is required.

Gaussian curves with `F, σ > 0` and cosine curves with `r₀ > 0` and `0 < r₁ < r₀`
give such models for any supplied compatible response laws. The returned models retain
those laws. Preferred cosine directions use representatives in `[0, 2 * π)`.
The Euclidean norm is used in the Gaussian exponent, and circle regularity is expressed
by the real pullback. This declaration requests model data, rather than proving it.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience* (MIT Press, 2001),
Chapter 3, §3.3, https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/;
L. F. Abbott and P. Dayan, "The effect of correlated variability on the accuracy of a
population code", *Neural Computation* 11(1) (1999), 91–101,
https://doi.org/10.1162/089976699300016827. -/
public def parametric_neural_tuning_models
    (D N : ℕ) (hD : 1 ≤ D) (hN : 1 ≤ N)
    (Θ : Set (EuclideanSpace ℝ (Fin D))) (hΘ : IsOpen Θ)
    (T : ℝ) (hT : 0 < T)
    (F σ : ℝ) (hF : 0 < F) (hσ : 0 < σ)
    (c : Fin N → EuclideanSpace ℝ (Fin D))
    (r₀ r₁ : ℝ) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr₁₀ : r₁ < r₀)
    (θ : Fin N → ℝ) (hθ : ∀ i, θ i ∈ Set.Ico 0 (2 * Real.pi))
    (gaussianResponse : PopulationResponseLaw Θ N T
      (fun s => gaussianTuning D N F σ c s.val))
    (cosineResponse : PopulationResponseLaw Real.Angle N T (cosineTuning N r₀ r₁ θ)) :
    {m : EuclideanPopulationTuningModel D N Θ T (gaussianTuning D N F σ c) //
      m.response = gaussianResponse} ×
    {m : CirclePopulationTuningModel N T (cosineTuning N r₀ r₁ θ) //
      m.response = cosineResponse} :=
  have _ := hσ
  have _ := hr₀
  have _ := hθ
  (⟨{ dimension_pos := hD
      population_pos := hN
      domain_open := hΘ
      exposure_pos := hT
      regularity := fun i => by
        have h : ContDiff ℝ 1 (fun s => gaussianTuning D N F σ c s i) := by
          unfold gaussianTuning
          exact contDiff_const.mul (Real.contDiff_exp.comp
            ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg).div_const _))
        exact h.contDiffOn
      positive := fun s _ i => mul_pos hF (Real.exp_pos _)
      response := gaussianResponse }, rfl⟩,
   ⟨{ population_pos := hN
      exposure_pos := hT
      regularity := fun i => by
        have h : (fun x : ℝ => cosineTuning N r₀ r₁ θ (x : Real.Angle) i) =
            fun x => r₀ + r₁ * Real.cos (x - θ i) := by
          funext x
          rw [cosineTuning, ← Real.Angle.coe_sub, Real.Angle.cos_coe]
        rw [h]
        exact contDiff_const.add (contDiff_const.mul
          (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)))
      positive := fun s i => by
        induction s using Real.Angle.induction_on with
        | h x =>
          rw [cosineTuning, ← Real.Angle.coe_sub, Real.Angle.cos_coe]
          nlinarith [Real.neg_one_le_cos (x - θ i)]
      response := cosineResponse }, rfl⟩)

end WantedExt.Biology.ParametricNeuralTuningWanted
