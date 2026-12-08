/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.LaplaceTransform.Basic

/-!
# Characteristic roots of the linearized distributed delay equation
-/

@[expose] public section

namespace WantedExt.Biology.CharacteristicRootsWanted

open MeasureTheory

/-- The complex-valued zero extension of a density on `[0, ∞)`. -/
noncomputable def complexZeroExtension (K : ℝ → ℝ) : ℝ → ℂ :=
  (Set.Ici (0 : ℝ)).indicator (fun t => (K t : ℂ))

/-- A characteristic root: for `K : ℝ → ℝ` and real `β`, `V`, `μ`, `k₁`, `k₂`, `γ`, a complex number
`z` such that the one-sided Laplace transform `L[K]` of `complexZeroExtension K` converges
absolutely at `(μ + z) / V` and `z - (k₁ - γ) - k₂ (β / V) L[K]((μ + z) / V) = 0`. -/
def IsCharacteristicRoot (K : ℝ → ℝ) (β V μ k₁ k₂ γ : ℝ) (z : ℂ) : Prop :=
  LaplaceConvergent (complexZeroExtension K) (((μ : ℂ) + z) / (V : ℂ)) ∧
    z - ((k₁ - γ : ℝ) : ℂ) - ((k₂ * (β / V) : ℝ) : ℂ) *
      laplace (complexZeroExtension K) (((μ : ℂ) + z) / (V : ℂ)) = 0

/-- **Characteristic roots of the linearized distributed delay equation.** Let `K` be a
probability density on `[0, ∞)`: it is nonnegative there, integrable there (including almost
everywhere measurability), and has integral one. Values of `K` on negative arguments are
ignored by `complexZeroExtension`. The endpoint `0` has zero Lebesgue measure, so normalization
on `[0, ∞)` also normalizes the one-sided transform on `(0, ∞)`.

For `β > 0`, `V > 0`, `μ ≥ 0` and arbitrary real `k₁`, `k₂`, `γ`, consider the characteristic
equation `λ - (k₁ - γ) - k₂ (β / V) L[K]((μ + λ) / V) = 0` on the domain of absolute
convergence. If `|k₂| (β / V) L[K](μ / V) < γ - k₁`, every characteristic root has negative
real part. If `k₂ (β / V) L[K](μ / V) > γ - k₁`, a strictly positive real characteristic root
exists. The threshold uses the real part of the complex transform: at the nonnegative real
argument `μ / V`, the transform is real and absolutely convergent. Here `V`, `μ`, `γ` denote
the source's equilibrium coefficients `V_a^*`, `μ^*`, `γ^*`.

Source: T. Cassidy, M. Craig and A. R. Humphries, "Equivalences between age structured models
and state dependent distributed delay differential equations", Mathematical Biosciences and
Engineering 16(5) (2019), 5419–5450, Section 3.1, equation (3.7) and Proposition 3.2,
pages 5426–5429, https://doi.org/10.3934/mbe.2019270. -/
theorem_wanted characteristic_roots (K : ℝ → ℝ)
    (hK_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ K t)
    (hK_integrable : IntegrableOn K (Set.Ici (0 : ℝ)))
    (hK_mass : ∫ t : ℝ in Set.Ici 0, K t = 1)
    (β V μ k₁ k₂ γ : ℝ) (hβ : 0 < β) (hV : 0 < V) (hμ : 0 ≤ μ) :
    (|k₂| * (β / V) * (laplace (complexZeroExtension K) ((μ / V : ℝ) : ℂ)).re <
        γ - k₁ →
      ∀ z : ℂ, IsCharacteristicRoot K β V μ k₁ k₂ γ z → z.re < 0) ∧
    (γ - k₁ < k₂ * (β / V) * (laplace (complexZeroExtension K) ((μ / V : ℝ) : ℂ)).re →
      ∃ r : ℝ, 0 < r ∧ IsCharacteristicRoot K β V μ k₁ k₂ γ (r : ℂ))

end WantedExt.Biology.CharacteristicRootsWanted
