/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.Probability.Statistics.MLEAsymptoticNormality

@[expose] public section

open MeasureTheory Filter Topology

namespace WantedExt.Economics.ParametricSubmodelsWanted

/-- The mean-zero subspace of `L²(P₀)`, expressed as orthogonality to constants. -/
noncomputable def meanZeroL2 (𝓧 : Type*) [MeasurableSpace 𝓧]
    (P₀ : ProbabilityMeasure 𝓧) : Submodule ℝ (Lp ℝ 2 (P₀ : Measure 𝓧)) :=
  (Submodule.span ℝ
    ({Lp.const 2 (P₀ : Measure 𝓧) (1 : ℝ)} : Set (Lp ℝ 2 (P₀ : Measure 𝓧)))).orthogonal

/-- Quadratic-mean differentiation at zero, using the pairwise reference measure `Pη + P₀`.
The nonnegative extended integral retains infinite errors, and the punctured filter
excludes division by zero. -/
def HasQuadraticMeanDerivative (𝓧 : Type*) [MeasurableSpace 𝓧]
    (P : ℝ → ProbabilityMeasure 𝓧) (P₀ : ProbabilityMeasure 𝓧) (s : 𝓧 → ℝ) : Prop :=
  Tendsto (fun η : ℝ =>
    let ν : Measure 𝓧 := (P η : Measure 𝓧) + (P₀ : Measure 𝓧)
    let pη : 𝓧 → ℝ := fun x => ((P η : Measure 𝓧).rnDeriv ν x).toReal
    let p₀ : 𝓧 → ℝ := fun x => ((P₀ : Measure 𝓧).rnDeriv ν x).toReal
    ∫⁻ x, ENNReal.ofReal
      (((Real.sqrt (pη x) - Real.sqrt (p₀ x)) / η -
        (1 / 2 : ℝ) * s x * Real.sqrt (p₀ x)) ^ 2) ∂ν) (𝓝[≠] 0) (𝓝 0)

/-- The defining data for regular submodels, their tangent space, and pathwise derivatives. -/
structure SemiparametricDifferentialStructure (𝓧 : Type*) [MeasurableSpace 𝓧]
    (model : Set (ProbabilityMeasure 𝓧)) (P₀ : model) where
  meanZero_iff : ∀ h : Lp ℝ 2 (P₀.1 : Measure 𝓧),
    h ∈ meanZeroL2 𝓧 P₀.1 ↔ ∫ x, h x ∂(P₀.1 : Measure 𝓧) = 0
  regular : (ℝ → model) → meanZeroL2 𝓧 P₀.1 → Prop
  regular_iff : ∀ (γ : ℝ → model) (s : meanZeroL2 𝓧 P₀.1),
    regular γ s ↔ γ 0 = P₀ ∧
      HasQuadraticMeanDerivative 𝓧 (fun η => (γ η).1) P₀.1 s.1
  tangentSet : Set (meanZeroL2 𝓧 P₀.1)
  mem_tangentSet_iff : ∀ s : meanZeroL2 𝓧 P₀.1,
    s ∈ tangentSet ↔ ∃ γ : ℝ → model, regular γ s
  tangentSpace : Submodule ℝ (meanZeroL2 𝓧 P₀.1)
  tangentSpace_eq : tangentSpace = (Submodule.span ℝ tangentSet).topologicalClosure
  pathwiseDifferentiable : (model → ℝ) → Prop
  pathwiseDifferentiable_iff : ∀ ψ : model → ℝ,
    pathwiseDifferentiable ψ ↔ ∃ φ : meanZeroL2 𝓧 P₀.1,
      ∀ (γ : ℝ → model) (s : meanZeroL2 𝓧 P₀.1), regular γ s →
        HasDerivAt (fun η => ψ (γ η)) (inner ℝ φ s) 0
  vectorPathwiseDifferentiable : ∀ k : ℕ, (model → Fin k → ℝ) → Prop
  vectorPathwiseDifferentiable_iff : ∀ (k : ℕ) (ψ : model → Fin k → ℝ),
    vectorPathwiseDifferentiable k ψ ↔
      ∀ j : Fin k, pathwiseDifferentiable (fun P => ψ P j)

/-- **Parametric submodels, tangent space, and pathwise differentiability.** For a family
`model` of probability laws and a true law `P₀ ∈ model`, construct the defining data: mean-zero
square-integrable scores; one-dimensional submodels differentiable in quadratic mean at
zero; their tangent set and its closed linear span in `L²₀(P₀)`; scalar pathwise
differentiability represented along every regular submodel by one influence function;
and coordinatewise pathwise differentiability for functionals into `ℝᵏ`.

For each parameter `η`, the DQM integral uses the Radon–Nikodym densities of `Pη` and `P₀`
with respect to `Pη + P₀`. Both laws are dominated by this finite measure, so their densities
are measurable and finite almost everywhere. No common reference measure for the curve
or absolute continuity of `Pη` with respect to `P₀` is required. Curves are total maps into
`model`; a locally defined curve can be extended by `P₀` outside its interval. The inner
product is Mathlib's `L²` inner product, hence the expectation of the product of the scores.

Sources: A. W. van der Vaart, *Asymptotic Statistics* (1998), Chapter 25, §25.3,
pp. 362–365, DOI: [10.1017/CBO9780511802256](https://doi.org/10.1017/CBO9780511802256);
W. K. Newey, "Semiparametric efficiency bounds", *Journal of Applied Econometrics*
5(2) (1990), §2, pp. 100–105, DOI: [10.1002/jae.3950050202](https://doi.org/10.1002/jae.3950050202).
-/
def_wanted semiparametricDifferentialStructure (𝓧 : Type*) [MeasurableSpace 𝓧]
    (model : Set (ProbabilityMeasure 𝓧)) (P₀ : model) :
    SemiparametricDifferentialStructure 𝓧 model P₀

end WantedExt.Economics.ParametricSubmodelsWanted
