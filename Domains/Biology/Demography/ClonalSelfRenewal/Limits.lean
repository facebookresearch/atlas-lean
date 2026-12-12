/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Demography.ClonalSelfRenewal.Comparison
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Tactic.Ring

/-! # Density limits and changes of coordinate at equal renewal peaks -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace Domains.Biology.Demography.ClonalSelfRenewal

/-- Strong `L¹` convergence of a density on the original open habitat. Integrability
of the profiles and limiting density is supplied in the applications below.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 1(ii)–(iii)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
def L1Limit (H : Habitat) (u : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  Tendsto (fun t => ∫ x in H.region, |u t x - g x|) atTop (𝓝 0)

/-- Flat convergence of the density measures to a given integral functional on real
bounded-Lipschitz tests. Supremum norm and Lipschitz constant at most one yield the same
convergence as a unit ball for their sum. Tests are taken on the ambient real line so
that even a peak at a boundary trait can be an atom of a limit.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 1(i), Remark 3 and the Appendix](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
def FlatLimit (H : Habitat) (u : ℝ → ℝ → ℝ) (L : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ t in atTop, ∀ φ : ℝ → ℝ,
    LipschitzWith 1 φ → (∀ x, |φ x| ≤ 1) →
      |(∫ x in H.region, φ x * u t x) - L φ| < ε

/-- The part of the initial dividing density at maximal renewal. Its integral controls
the normalization of both plateau limits, including the mature population.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Corollary 1, Theorem 1(ii) and its proof](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
noncomputable def plateauSeed (H : Habitat) (a f : ℝ → ℝ) (A : ℝ) : ℝ → ℝ :=
  (peaks H a A).indicator f

/-- Limiting density with total mass `m` on the plateau. A positive seed mass inside the
habitat is necessary for the normalization to represent that total mass.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 1(ii), Corollary 1 and its proof](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

Both compartments use the initial dividing density: initial mature cells in the integral
formula contribute a transient homogeneous term, not another stationary profile. -/
noncomputable def plateauDensity (H : Habitat) (a f : ℝ → ℝ) (A m : ℝ) (x : ℝ) : ℝ :=
  (m / mass H (plateauSeed H a f A)) * plateauSeed H a f A x

/-- The plateau normalization recovers the specified total, rather than retaining the
initial seed's total. It does not normalize a plateau that is only on the boundary.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 1(ii) and Corollary 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The normalization identity follows by linearity of integration. -/
theorem mass_plateauDensity (H : Habitat) (a f : ℝ → ℝ) (A m : ℝ)
    (h : mass H (plateauSeed H a f A) ≠ 0) : mass H (plateauDensity H a f A m) = m := by
  unfold plateauDensity mass
  rw [integral_const_mul]
  exact div_mul_cancel₀ m h

/-- Matching open neighborhoods of two interior peaks by a homeomorphism preserving the
renewal trait pointwise. Regularity of either direction is handled separately.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Theorem 3 and equation (6)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/). -/
structure PeakMatch (H : Habitat) (a : ℝ → ℝ) (x y : ℝ) where
  /-- Local change of coordinate between two open neighborhoods. -/
  chart : OpenPartialHomeomorph ℝ ℝ
  /-- First peak lies in the source neighborhood. -/
  mem_source : x ∈ chart.source
  /-- The chart maps the first peak to the second. -/
  maps_peak : chart x = y
  /-- Source neighborhood lies inside the habitat. -/
  source_in : chart.source ⊆ H.region
  /-- Target neighborhood lies inside the habitat. -/
  target_in : chart.target ⊆ H.region
  /-- Renewal values are preserved throughout the matched neighborhoods. -/
  preserves : ∀ z ∈ chart.source, a z = a (chart z)

/-- The dividing-cell weight transported from the first peak to the second is multiplied
by the absolute inverse derivative. Dividing by the sum of weights gives a fraction,
not a ratio between the two atom masses.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, equations (30)–(33)](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

This expression solves the source's ratio and total-mass equations. -/
noncomputable def firstPeakShare (f₁ f₂ inverseJacobian : ℝ) : ℝ :=
  f₁ * |inverseJacobian| / (f₁ * |inverseJacobian| + f₂)

/-- A signed quadratic change of variable, used as the inverse chart between a quadratic
and a quartic maximum. The sign is needed to distinguish the two sides of the peak.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Remark 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The published unsigned square is replaced by its signed version for a two-sided chart. -/
noncomputable def signedSquare (z : ℝ) : ℝ := z * |z|

/-- The signed inverse chart equates the quadratic and quartic losses from the peak.

Source: Busse, Gwiazda and Marciniak-Czochra, [PMC5018043, Remark 4](https://pmc.ncbi.nlm.nih.gov/articles/PMC5018043/).

The equality follows from `|z|^2 = z^2`. -/
theorem signedSquare_sq (z : ℝ) : signedSquare z ^ 2 = z ^ 4 := by
  rw [signedSquare, mul_pow, sq_abs]
  ring

end Domains.Biology.Demography.ClonalSelfRenewal
