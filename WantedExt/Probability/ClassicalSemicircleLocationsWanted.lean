/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.Semicircle

/-! # Classical semicircle eigenvalue locations (wanted) -/

@[expose] public section

open ProbabilityTheory

namespace MathlibExt.Probability.ClassicalSemicircleLocationsWanted

/-- **Classical semicircle eigenvalue locations.** For a positive matrix size `N`, the
locations are points `γ i` of `(-2, 2)`, each at its midpoint semicircle quantile: the
semicircle mass of `[-2, γ i]` is `(i.val + 1 / 2) / N`. The zero-based index `i : Fin N`
represents `k = i.val + 1`, so the level `(i.val + 1 / 2) / N` is `(k - 1 / 2) / N`. That
points with these quantiles increase strictly, and that each is the only point of `(-2, 2)` at
its level, are `classicalSemicircleLocations_strictMono` and
`classicalSemicircleLocations_unique`.

Source: P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the
characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253,
Section 1.2, equation (1.6), https://doi.org/10.1007/s00039-025-00701-5. -/
def_wanted classicalSemicircleLocations (N : ℕ) (hN : 1 ≤ N) :
    {γ : Fin N → ℝ // ∀ i : Fin N,
      γ i ∈ Set.Ioo (-2 : ℝ) 2 ∧
        (∫ x in (-2 : ℝ)..γ i, semicirclePDFReal x) = ((i.val : ℝ) + 1 / 2) / (N : ℝ)}

/-- **The classical semicircle eigenvalue locations increase strictly.** For a matrix size `N`,
points `γ i` of `(-2, 2)` at the midpoint semicircle quantiles, the semicircle mass of
`[-2, γ i]` being `(i.val + 1 / 2) / N` for each `i`, satisfy `γ₁ < γ₂ < ⋯ < γ_N`.

The quantile equations are those of `classicalSemicircleLocations` (Bourgade, Lopatto and
Zeitouni, Section 1.2, equation (1.6)); this property is an elementary consequence of them. -/
theorem_wanted classicalSemicircleLocations_strictMono (N : ℕ) (γ : Fin N → ℝ)
    (hγ : ∀ i : Fin N, γ i ∈ Set.Ioo (-2 : ℝ) 2 ∧
      (∫ x in (-2 : ℝ)..γ i, semicirclePDFReal x) = ((i.val : ℝ) + 1 / 2) / (N : ℝ)) :
    StrictMono γ

/-- **Each classical semicircle location is the only point at its level.** For a matrix size `N`
and points `γ i` of `(-2, 2)` at the midpoint semicircle quantiles, the semicircle mass of
`[-2, γ i]` being `(i.val + 1 / 2) / N` for each `i`, a point `t` of `(-2, 2)` whose semicircle
mass of `[-2, t]` is `(i.val + 1 / 2) / N` equals `γ i`.

The quantile equations are those of `classicalSemicircleLocations` (Bourgade, Lopatto and
Zeitouni, Section 1.2, equation (1.6)); this property is an elementary consequence of them. -/
theorem_wanted classicalSemicircleLocations_unique (N : ℕ) (γ : Fin N → ℝ)
    (hγ : ∀ i : Fin N, γ i ∈ Set.Ioo (-2 : ℝ) 2 ∧
      (∫ x in (-2 : ℝ)..γ i, semicirclePDFReal x) = ((i.val : ℝ) + 1 / 2) / (N : ℝ))
    (i : Fin N) (t : ℝ) (ht : t ∈ Set.Ioo (-2 : ℝ) 2)
    (hq : (∫ x in (-2 : ℝ)..t, semicirclePDFReal x) = ((i.val : ℝ) + 1 / 2) / (N : ℝ)) :
    t = γ i

end MathlibExt.Probability.ClassicalSemicircleLocationsWanted
