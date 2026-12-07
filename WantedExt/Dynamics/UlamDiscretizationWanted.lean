/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.UlamDiscretization

@[expose] public section

namespace MathlibExt.Dynamics.UlamDiscretizationWanted

open MeasureTheory Set
open MathlibExt.Dynamics.UlamDiscretization
open scoped BigOperators Matrix ENNReal

/-- **Ulam's discretization of the transfer operator.** For a measurable self-map of
`[0,1]`, the matrix of fractions sent between equal partition cells is row-stochastic and
has a stationary probability row vector. For a nonsingular map, the transfer of every
signed step density satisfies Perron–Frobenius duality, and partition averaging gives
the step density with masses `v ᵥ* P`. Stationary probability masses yield a nonnegative
density of integral one fixed by transfer followed by averaging.

The existing partition uses `n + 1` cells indexed by `Fin (n + 1)`, covering every positive
cell count. Its last cell includes `1`. The map is represented by a measurable real-valued
extension taking the unit interval into itself; nonsingularity is absolute continuity
of the pushed-forward restricted Lebesgue measure. `transferStep` represents the transfer
operator on the step densities used by the discretization.

Sources: S. M. Ulam, *A Collection of Mathematical Problems*, Interscience Tracts in Pure
and Applied Mathematics 8, Interscience, New York, 1960; T.-Y. Li, *Finite approximation
for the Frobenius-Perron operator. A solution to Ulam's conjecture*, Journal of
Approximation Theory 17 (1976), 177–186, <https://doi.org/10.1016/0021-9045(76)90037-X>.
Uses the model and statement of `MathlibExt.Dynamics.UlamDiscretization.ulam_discretization`. -/
theorem_wanted ulam_discretization (n : ℕ) {T : ℝ → ℝ} (hT : Measurable T)
    (hmap : MapsTo T (Icc 0 1) (Icc 0 1)) :
    let P := transitionMatrix n T
    P ∈ Matrix.rowStochastic ℝ (Fin (n + 1)) ∧
      (∃ p : Fin (n + 1) → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ p ᵥ* P = p) ∧
      (unitMeasure.map T ≪ unitMeasure →
        (∀ v : Fin (n + 1) → ℝ,
          Integrable (transferStep n T v) unitMeasure ∧
          (∀ s : Set ℝ, MeasurableSet s →
            (∫ x in s, transferStep n T v x ∂unitMeasure) =
              ∫ x in T ⁻¹' s, stepDensity n v x ∂unitMeasure) ∧
          cellAverage n (transferStep n T v) = stepDensity n (v ᵥ* P)) ∧
        ∀ p : Fin (n + 1) → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → p ᵥ* P = p →
          (∀ x, 0 ≤ stepDensity n p x) ∧ (∫ x, stepDensity n p x ∂unitMeasure) = 1 ∧
          cellAverage n (transferStep n T p) = stepDensity n p)

end MathlibExt.Dynamics.UlamDiscretizationWanted
