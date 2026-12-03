/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

/-!
# Normal limits for detectable IBD rates on a marked Kingman genealogy

Samples are haploid; time is measured in units of the constant population size and lengths in
Morgans. A single genealogy and its left and right crossover clocks supply all pairs. The sign
condition concerns the conditional expectation of a product given the *sum* of the remaining
centered indicators; pairwise nonnegative covariance is not substituted for it. It is required
for every pair of each sufficiently late row: discarding a finite prefix does not change a
weak limit. This is the continuous-time coalescent model, not a discrete-population limit.

Source: S. D. Temple and E. A. Thompson, *Identity-by-descent segments in large samples*,
Theoretical Population Biology (2025), Eq. (5), §3 (Theorems 3.1 and 3.3) and Theorem 4.3,
<https://doi.org/10.1016/j.tpb.2025.06.003>.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Asymptotics
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD

/-- Theorem 3.1 (right) and Theorem 3.3 (spanning). The centered pair count, divided by the
square root of the sum of the marginal variances, tends weakly to the standard normal. -/
theorem_wanted tendsto_standardized (e : Extent) (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w)
    (hsign : ∀ᶠ k in atTop, ConditionalSign (law (n k)) (hit e (N k) (w k))) :
    TendstoInDistribution (fun k => standardized (law (n k)) (hit e (N k) (w k))) atTop id
      (fun k => law (n k)) (gaussianReal 0 1)

/-- Theorem 4.3. Fixed, disjoint, equally sized samples are blocks of one pooled tree, not
independent finite samples. Only the *limit* is the product of standard normals. -/
theorem_wanted tendsto_standardized_blocks (ℓ : ℕ) (e : Extent) (n : ℕ → ℕ) (N w : ℕ → ℝ)
    (hscale : Regime n N w)
    (hsign : ∀ᶠ k in atTop, ∀ i : Fin ℓ, ConditionalSign (law (ℓ * n k))
      (fun s : LineagePair (n k) => hit e (N k) (w k) (blockPair i s))) :
    TendstoInDistribution (fun k ω (i : Fin ℓ) => standardized (law (ℓ * n k))
      (fun s : LineagePair (n k) => hit e (N k) (w k) (blockPair i s)) ω) atTop id
      (fun k => law (ℓ * n k)) (Measure.pi fun _ : Fin ℓ => gaussianReal 0 1)

/-- The two-leaf transform of Eq. (5), for any labeled pair on the common tree. -/
theorem_wanted integral_hit_right {n : ℕ} (s : LineagePair n) {N w : ℝ}
    (hN : 0 < N) (hw : 0 ≤ w) :
    (∫ ω, hit .right N w s ω ∂law n) = (1 + 2 * N * w)⁻¹

/-- Marginal orders from §3, Eq. (5) and the bounds following Eq. (9) and before Theorem 3.3.
Two pairs covering `m` labels have variance order `1/(Nw)` when equal (`m=2`), covariance
order `1/(Nw)²` with one common label (`m=3`), and `1/(Nw)³` when disjoint (`m=4`). -/
theorem_wanted covariance_hit_isBigO {m : ℕ} (s t : LineagePair m)
    (hcover : s.val ∪ t.val = Finset.univ) (e : Extent) (N w : ℕ → ℝ)
    (hN : ∀ k, 0 < N k) (hw : ∀ k, 0 < w k)
    (hscale : Tendsto (fun k => N k * w k) atTop atTop) :
    (fun k => covariance (hit e (N k) (w k) s) (hit e (N k) (w k) t) (law m))
      =O[atTop] (fun k => ((N k * w k) ^ (m - 1))⁻¹)

end WantedExt.Biology.PopulationGenetics.Coalescent.DetectableIBD
