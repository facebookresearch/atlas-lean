/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.RNAEndpointDistance
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Generating functions and the limiting endpoint-distance law

Source: H. S. W. Han and C. M. Reidys, *The 5′–3′ distance of RNA secondary structures*,
J. Comput. Biol. 19 (2012), 867–878; arXiv:1104.3316v3, Theorems 1, 4, 5 and Corollary 1.
The canonical-stack identity uses the corrected factor in Theorem 5 of this version.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.RNAEndpointDistanceWanted

open Domains.Biology.ComputationalBiology.RNAEndpointDistance PowerSeries Filter
open scoped Asymptotics Topology BigOperators

/-- **Counting series by length.** For all natural `r,n`, `[zⁿ] Sᵣ(z) = total r n`, counting
structures with minimum stack length `r`, including the empty structure at length zero.
Source: Han–Reidys, arXiv:1104.3316v3, §§3, 6. -/
noncomputable def totalSeries (r : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (total r n : ℝ)

/-- **Distance-marked counting series.** For natural `r,n` and real `u`, the length coefficient
`[zⁿ] Wᵣ(z,u) = ∑_{0 ≤ d < n} count r n d · uᵈ`; in particular `[z⁰] Wᵣ = 0`.
Source: Han–Reidys, arXiv:1104.3316v3, Theorems 1, 5. -/
noncomputable def distanceSeries (r : ℕ) (u : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ ∑ d ∈ Finset.range n, (count r n d : ℝ) * u ^ d

/-- **Unrestricted distance frequency.** `frequency n d = count 1 n d / total 1 n` in `ℝ`.
For `n > 0` this is the probability of distance `d` at uniform length `n` and stack bound one;
at `n = 0` the numerator is zero. Source: Han–Reidys, arXiv:1104.3316v3, Theorem 4. -/
noncomputable def frequency (n d : ℕ) : ℝ := (count 1 n d : ℝ) / total 1 n

/-- **Limit generating-function numerator.** `m₁(u) = (−7 + 3√5)u` for real `u`.
Source: Han–Reidys, arXiv:1104.3316v3, Theorem 4. -/
noncomputable def limitNumerator (u : ℝ) : ℝ := (-7 + 3 * Real.sqrt 5) * u

/-- **Limit generating-function denominator.** For real `u`,
`m₂(u) = −2 − 2(−3+√5)u + (−15+7√5)u² + (22−10√5)u³ + 2(−9+4√5)u⁴`.
Source: Han–Reidys, arXiv:1104.3316v3, Theorem 4. -/
noncomputable def limitDenominator (u : ℝ) : ℝ :=
  -2 - 2 * (-3 + Real.sqrt 5) * u + (-15 + 7 * Real.sqrt 5) * u ^ 2 +
    (22 - 10 * Real.sqrt 5) * u ^ 3 + 2 * (-9 + 4 * Real.sqrt 5) * u ^ 4

/-- **Exponential tail scale.** `δ = (−1 − √5 + √(38 + 18√5))/4`.
Source: Han–Reidys, arXiv:1104.3316v3, Corollary 1. -/
noncomputable def tailScale : ℝ := (-1 - Real.sqrt 5 + Real.sqrt (38 + 18 * Real.sqrt 5)) / 4

/-- **Endpoint-distance law.** Write `Sᵣ = totalSeries r`, `Wᵣ = distanceSeries r u` and
`z = X` in `ℝ⟦z⟧`. There is a series `R` with `R(0)=1`, `R²=(z²+z+1)(z²−3z+1)` and
`2z²S₁=1−z+z²−R`. For every `r ≥ 1` and real `u`, put `v=C(u)`, `l=1−zv`,
`a=z^(2r)(Sᵣ−1)`, `b=l²(1−z²+z^(2r))−lv²a`; then `Wᵣ b l = v a l + z b`.

At stack bound one there is `q : ℕ → ℝ` with `q(0)=0`, `q(d) ≥ 0` and `∑ q(d)=1`, such that
`frequency n d → q(d)` as `n → ∞` for each `d ≥ 1`. For real `|u| < 1`,
`∑ q(d)uᵈ = limitNumerator u / limitDenominator u`. For some `c > 0`, as `d → ∞`,
`q(d) ∼ (c/δ)(d+1)δ^(−(d+1))`, where `δ = tailScale`. For every `ε > 0` some `D : ℕ`
satisfies `1 − ∑_{d=0}^D frequency n d < ε` for all sufficiently large `n`.

Source: Han–Reidys, J. Comput. Biol. 19 (2012), 867–878; arXiv:1104.3316v3,
Theorems 1, 4, 5 and Corollary 1. Tightness follows from the normalized pointwise limit. -/
public theorem_wanted endpointDistanceLaw :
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

end WantedExt.Biology.ComputationalBiology.RNAEndpointDistanceWanted
