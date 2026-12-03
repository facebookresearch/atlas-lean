/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import Batteries.Util.ProofWanted
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Inverse
import MathlibExt.Combinatorics.Enumerative.NoncrossingEndpoint

/-!
# The endpoint-distance law for finite noncrossing matchings

H. S. W. Han and C. M. Reidys, *The 5'-3' distance of RNA secondary structures*,
J. Comput. Biol. 19 (2012), 867–878, §§3–6 (arXiv:1104.3316).
-/

namespace NoncrossingEndpoint

open PowerSeries Filter
open scoped Asymptotics Topology BigOperators

/-- The counting series includes one empty diagram. -/
noncomputable def totalSeries (r : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (total r n : ℝ)

/-- Mark the endpoint distance by `u`; the coefficients in the length variable are
polynomials evaluated at `u`. Distances on `n` points are at most `n-1`. -/
noncomputable def distanceSeries (r : ℕ) (u : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ ∑ d ∈ Finset.range n, (count r n d : ℝ) * u ^ d

/-- Point probability under the uniform counting law at a fixed positive length. -/
noncomputable def frequency (n d : ℕ) : ℝ := (count 1 n d : ℝ) / total 1 n

/-- Numerator and denominator of the limiting probability generating function. -/
noncomputable def limitNumerator (u : ℝ) : ℝ := (-7 + 3 * Real.sqrt 5) * u

noncomputable def limitDenominator (u : ℝ) : ℝ :=
  -2 - 2 * (-3 + Real.sqrt 5) * u + (-15 + 7 * Real.sqrt 5) * u ^ 2 +
    (22 - 10 * Real.sqrt 5) * u ^ 3 + 2 * (-9 + 4 * Real.sqrt 5) * u ^ 4

/-- Exponential scale of the limiting mass function at large distance. -/
noncomputable def tailScale : ℝ := (-1 - Real.sqrt 5 + Real.sqrt (38 + 18 * Real.sqrt 5)) / 4

/-- The exact length-and-distance series (including the canonical stack restriction), point
limits under the uniform law, their generating function and asymptotic tail, and tightness
in the size parameter. The branch of the enumeration radical has constant coefficient one.
Multiplying the series identities by their denominators avoids division by a nonunit `X²`.
The unrestricted stack case is the specialization `r = 1`. -/
theorem_wanted endpointDistanceLaw :
    (let z : PowerSeries ℝ := X
     ∃ root : PowerSeries ℝ, constantCoeff root = 1 ∧
       root ^ 2 = (z ^ 2 + z + 1) * (z ^ 2 - 3 * z + 1) ∧
       2 * z ^ 2 * totalSeries 1 = 1 - z + z ^ 2 - root) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ u : ℝ,
      let z : PowerSeries ℝ := X
      let v := PowerSeries.C u
      let l := 1 - z * v
      let a := z ^ (2 * r) * (totalSeries r - 1)
      let b := l ^ 2 * (1 - z ^ 2 + z ^ (2 * r)) - l * v ^ 2 * a
      distanceSeries r u * b * l = v * a * l + z * b) ∧
    (∃ q : ℕ → ℝ, q 0 = 0 ∧ (∀ d, 0 ≤ q d) ∧ HasSum q 1 ∧
      (∀ d : ℕ, 1 ≤ d → Tendsto (fun n ↦ frequency n d) atTop (𝓝 (q d))) ∧
      (∀ u : ℝ, |u| < 1 → HasSum (fun d ↦ q d * u ^ d) (limitNumerator u / limitDenominator u)) ∧
      (∃ c : ℝ, 0 < c ∧ q ~[atTop]
        (fun d : ℕ ↦ (c / tailScale) * (d + 1 : ℝ) * tailScale⁻¹ ^ (d + 1)))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ᶠ n : ℕ in atTop,
      1 - (∑ d ∈ Finset.range (D + 1), frequency n d) < ε

end NoncrossingEndpoint
