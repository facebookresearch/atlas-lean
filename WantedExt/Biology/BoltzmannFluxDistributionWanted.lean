/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Boltzmann flux distributions and entropy-based information cost -/

@[expose] public section

namespace WantedExt.Biology.BoltzmannFluxDistributionWanted

open MeasureTheory
open MathlibExt.Biology.Dynamics.SystemsBiology

/-- On a nonempty, bounded steady-state flux polytope of affine dimension `D ≥ 1`,
the Boltzmann density is proportional to `exp (β * growth v)` for `β ≥ 0`.
Its mean growth and differential entropy are the corresponding integrals, and its
information cost is the entropy deficit relative to the uniform density at `β = 0`.
Entropy and information cost use base-two logarithms and are measured in bits.

Fluxes carry the Euclidean metric. The normalized Euclidean Hausdorff measure
`μHE[D]` gives intrinsic `D`-dimensional volume, including for polytopes of lower
dimension than the ambient flux space. Positive finite volume, a positive partition
function, and integrability express the probability and finite-entropy semantics.
The stoichiometric matrix has metabolite rows and reaction columns.

Source: D. De Martino, A. M. C. Andersson, T. Bergmiller, C. C. Guet and G. Tkačik,
"Statistical mechanics for metabolic networks during steady state growth",
Nature Communications 9 (2018), 2988, Methods, Eqs. (5)–(10),
https://doi.org/10.1038/s41467-018-05417-9. -/
theorem_wanted exists_boltzmannFluxDistribution {m n D : ℕ}
    (S : Matrix (Fin m) (Fin n) ℝ) (l u ξ : Fin n → ℝ)
    (hlu : l ≤ u) (hP : (fbaFeasible S l u 0).Nonempty) (hD : 1 ≤ D)
    (hdim : Module.finrank ℝ
      (affineSpan ℝ ((WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
        fbaFeasible S l u 0)).direction = D) :
    let P : Set (EuclideanSpace ℝ (Fin n)) := WithLp.ofLp ⁻¹' fbaFeasible S l u 0
    let μ : Measure (EuclideanSpace ℝ (Fin n)) := μHE[D]
    let growth : EuclideanSpace ℝ (Fin n) → ℝ := fun v => ∑ i, ξ i * v i
    0 < μ P ∧ μ P < ⊤ ∧
      ∃ (Z : ℝ → ℝ) (density : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
        (meanGrowth entropy informationCost : ℝ → ℝ),
        (∀ v ∈ P, density 0 v = 1 / (μ P).toReal) ∧
        ∀ β : ℝ, 0 ≤ β →
          Z β = (∫ v in P, Real.exp (β * growth v) ∂μ) ∧
          IntegrableOn (fun v => Real.exp (β * growth v)) P μ ∧
          0 < Z β ∧
          (∀ v ∈ P, density β v = Real.exp (β * growth v) / Z β) ∧
          (∀ v ∈ P, 0 < density β v) ∧
          IntegrableOn (density β) P μ ∧
          (∫ v in P, density β v ∂μ) = 1 ∧
          IntegrableOn (fun v => growth v * density β v) P μ ∧
          meanGrowth β = (∫ v in P, growth v * density β v ∂μ) ∧
          IntegrableOn (fun v => density β v * Real.logb 2 (density β v)) P μ ∧
          entropy β = -(∫ v in P, density β v * Real.logb 2 (density β v) ∂μ) ∧
          informationCost β = entropy 0 - entropy β

end WantedExt.Biology.BoltzmannFluxDistributionWanted
