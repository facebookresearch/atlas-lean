/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDRight
public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDCovarianceHitIsBigO

/-!
# Conditional normal limits for spanning IBD segments

For haploid samples, `N` is the gene-copy population size (twice the diploid individual count).
A time unit is `N` generations and thresholds `w` are measured in Morgans.
The spanning event uses the sum of the left and right extents on the same marked Kingman tree.
The sign condition is given the sum of the other centered indicators, for every pair in every
sufficiently late row. A finite prefix is immaterial to weak convergence.

The one-sided event is different: `Regime.not_eventually_sign_right` and
`Regime.not_eventually_block_sign_right` prove that its sign premise is incompatible with this
regime, in the scalar model and in every nonempty block. The corresponding conditional
implications therefore yield no distributional conclusion for an admissible right-sided array.
This does not decide whether the right-sided standardized counts themselves converge normally.
Nor does the argument about cuts apply to the sum of the two extents.

Source: S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*,
Theoretical Population Biology (2025), Eq. (5), §3 (Theorems 3.1 and 3.3) and Theorem 4.3,
<https://doi.org/10.1016/j.tpb.2025.06.003>.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Asymptotics
open ProbabilityTheory.FiniteFamily
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD

/-- Theorem 3.3, for the **spanning** event. The centered pair count divided by the square root
of the sum of its marginal variances tends weakly to the standard normal, conditional on the
stated sign assumption for these spanning indicators. `N` counts haploid gene copies (twice the
diploid individual count), time is in units of `N` generations, and `w` is in Morgans. -/
theorem_wanted tendsto_standardized_spanning (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w)
    (hsign : ∀ᶠ k in atTop, ConditionalSign (law (n k)) (hit .spanning (N k) (w k))) :
    TendstoInDistribution (fun k => normalizedCenteredSum (law (n k)) (hit .spanning (N k) (w k)))
      atTop id (fun k => law (n k)) (gaussianReal 0 1)

/-- Spanning-segment version of Theorem 4.3. Fixed, disjoint, equally sized samples are blocks
of one pooled tree. `N` is the population gene-copy count (`2D` for `D` diploid individuals); `w`
is in Morgans and one coalescent unit equals `N` generations. Only the limit is a product of
independent standard normals. -/
theorem_wanted tendsto_standardized_spanning_blocks (ℓ : ℕ) (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w)
    (hsign : ∀ᶠ k in atTop, ∀ i : Fin ℓ, ConditionalSign (law (ℓ * n k))
      (fun s : LineagePair (n k) => hit .spanning (N k) (w k) (blockPair i s))) :
    TendstoInDistribution (fun k ω (i : Fin ℓ) => normalizedCenteredSum (law (ℓ * n k))
      (fun s : LineagePair (n k) => hit .spanning (N k) (w k) (blockPair i s)) ω) atTop id
      (fun k => law (ℓ * n k)) (Measure.pi fun _ : Fin ℓ => gaussianReal 0 1)

end WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD
