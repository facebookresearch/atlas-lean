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
locations are strictly increasing points in `(-2, 2)`, each uniquely determined there by
its midpoint semicircle quantile. The zero-based index `i : Fin N` represents
`k = i.val + 1`, so the level `(i.val + 1 / 2) / N` is `(k - 1 / 2) / N`.

Source: P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the
characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253,
Section 1.2, equation (1.6), https://doi.org/10.1007/s00039-025-00701-5. -/
def_wanted classicalSemicircleLocations (N : ℕ) (hN : 1 ≤ N) :
    {γ : Fin N → ℝ // StrictMono γ ∧
      ∀ i : Fin N,
        γ i ∈ Set.Ioo (-2 : ℝ) 2 ∧
        (∫ x in (-2 : ℝ)..γ i, semicirclePDFReal x) =
          ((i.val : ℝ) + 1 / 2) / (N : ℝ) ∧
        ∀ t : ℝ, t ∈ Set.Ioo (-2 : ℝ) 2 →
          (∫ x in (-2 : ℝ)..t, semicirclePDFReal x) =
            ((i.val : ℝ) + 1 / 2) / (N : ℝ) → t = γ i}

end MathlibExt.Probability.ClassicalSemicircleLocationsWanted
