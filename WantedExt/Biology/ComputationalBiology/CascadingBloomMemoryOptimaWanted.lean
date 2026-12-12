/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Assembly.CascadingBloomFilter

/-!
# Memory optimization of cascading Bloom filters

The membership algorithm and the memory series of Salikhov, Sacomoto and Kucherov are already
proved in `CascadingBloomFilter`. This module states the missing optimization results for those
series, using the exact exponential-approximation base `fpBase`, not its rounded value 0.6185.
The functions are continuous memory estimates, not memory bounds proved from random hashes.

* With six non-node extensions per node, the uniform-ratio objective has a unique positive
  minimizer near 5.465 and uses about 8.45 bits per node, as the source reports.
* For unrestricted positive real first and later ratios, the two-ratio objective has an
  unattained infimum `(log 6 + 2) / (-log fpBase)`, about 7.89205. This is derived here, not
  asserted by the source; its reported 7.93 is not the unrestricted infimum.
* With the additional continuous constraint that each filter's optimal hash count is at least
  one (`r log 2 ≥ 1`), the later ratio is `1 / log 2` at the optimum, the first ratio is near
  4.409, and the objective is about 7.93322. This constrained interpretation of the source's
  numerical values is derived here; the source does not state the constraint.

No new claim about the probabilistic size estimates, finite cascades or integral numbers of
hash functions is made. The source's optimization claim and its domain issue are recorded in
the pull request rather than silently imposing the additional constraint on its formula.

Source: K. Salikhov, G. Sacomoto and G. Kucherov, "Using cascading Bloom filters to improve the
memory usage for de Brujin graphs", Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, sections "Memory and time usage" and
"Using different values of r for different filters", equations (3) and (4).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CascadingBloomMemoryOptimaWanted

open Filter Set
open scoped Topology
open Cslib.Bioinformatics.Assembly.CascadingBloomFilter (fpBase)

/-- The uniform-ratio infinite-cascade memory estimate with six non-node extensions per node:
`r (1 + 6 c^r) / (1 - c^r)`, where `c = fpBase`. Its intended domain is `r > 0`.
The existing `hasSum_filterBits_const` identifies this expression with the memory series.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, "Memory and time usage", equation (3). -/
noncomputable def uniformCost (r : ℝ) : ℝ :=
  (1 + 6 * fpBase ^ r) * r / (1 - fpBase ^ r)

/-- The infinite-cascade estimate when the first filter has ratio `a` and every later filter
has ratio `b`: `a + b (6 c^a + c^b) / (1 - c^b)`. The intended domain is `a, b > 0`.
The existing `hasSum_filterBits_two` identifies this expression with the memory series.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, "Using different values of r for different filters",
equation (4), specialized to one ratio after the first filter. -/
noncomputable def twoRatioCost (a b : ℝ) : ℝ :=
  a + b * (6 * fpBase ^ a + fpBase ^ b) / (1 - fpBase ^ b)

/-- For a fixed later ratio `b > 0`, the first-ratio critical point of `twoRatioCost` is
`log (6 (-log c) b / (1 - c^b)) / (-log c)`. The expression has a positive value on that domain.
It is derived here from the source's objective; the source gives only a numerical optimum.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, equation (4). -/
noncomputable def bestFirstRatio (b : ℝ) : ℝ :=
  Real.log (6 * (-Real.log fpBase) * b / (1 - fpBase ^ b)) / (-Real.log fpBase)

/-- The unattained lower limit `(log 6 + 2) / (-log c)` of the continuous two-ratio objective
on the positive quadrant, about 7.89205 bits per node. This number is derived here; it is not
the source's reported 7.93-bit minimum.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, equation (4), whose unrestricted limit is considered here. -/
noncomputable def unrestrictedLimit : ℝ :=
  (Real.log 6 + 2) / (-Real.log fpBase)

/-- **Uniform memory optimum.** There is a positive ratio `r` in `(5.46, 5.47)` whose memory
estimate lies in `(8.45, 8.455)`. It globally minimizes `uniformCost` over every positive ratio,
and equality of the cost at another positive ratio forces that ratio to be `r`.
These intervals make the source's approximate 5.464 and 8.45 precise for the exact `fpBase`.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, the minimum stated immediately after equation (3).
The source uses the rounded base 0.6185; the exact-base numerical intervals are derived here. -/
theorem_wanted uniformCost_unique_minimum :
    ∃ r : ℝ, r ∈ Ioo 5.46 5.47 ∧ uniformCost r ∈ Ioo 8.45 8.455 ∧
      ∀ s : ℝ, 0 < s → uniformCost r ≤ uniformCost s ∧
        (uniformCost s ≤ uniformCost r → s = r)

/-- **The unrestricted two-ratio objective has an infimum, not a minimum.** Every positive pair
has cost strictly above `unrestrictedLimit`, and `bestFirstRatio b` is positive for every `b > 0`.
Its cost tends to that lower limit as `b → 0` from above. No positive pair globally minimizes
`twoRatioCost` on the positive quadrant. The limit lies in `(7.892, 7.893)`.

The source does not prove this statement. It reports a 7.93-bit minimum without specifying a
lower bound on ratios; this is the unrestricted continuous reading of its formula instead.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, equation (4); the infimum and non-attainment are
derived here. -/
theorem_wanted twoRatioCost_unrestricted_infimum :
    unrestrictedLimit ∈ Ioo 7.892 7.893 ∧
      (∀ a b : ℝ, 0 < a → 0 < b → unrestrictedLimit < twoRatioCost a b) ∧
      (∀ b : ℝ, 0 < b → 0 < bestFirstRatio b) ∧
      Tendsto (fun b : ℝ => twoRatioCost (bestFirstRatio b) b) (𝓝[>] 0)
        (𝓝 unrestrictedLimit) ∧
      ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ∀ u v : ℝ, 0 < u → 0 < v → twoRatioCost a b ≤ twoRatioCost u v

/-- **At least one optimal hash per filter gives the reported two-ratio values.** Set
`b = 1 / log 2` and `a = bestFirstRatio b`. Both ratios meet the extra constraint
`r log 2 ≥ 1`, with `b ∈ (1.44, 1.45)` and `a ∈ (4.40, 4.42)`. The estimate is in
`(7.93, 7.935)`. This pair is the unique global minimum among pairs satisfying that constraint.

The source does not prove this constrained statement and does not state its extra constraint.
It reports `r₁ ≈ 4.41`, later `rᵢ ≈ 1.44` and about 7.93 bits. Here the domain is explicit;
this is a continuous relaxation, not a model imposing integral numbers of hash functions.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, the numerical values after equation (4) and
"Preliminaries", which uses the optimal hash count `r log 2`; this interpretation is
derived here. -/
theorem_wanted twoRatioCost_oneHash_minimum :
    let b : ℝ := 1 / Real.log 2
    let a := bestFirstRatio b
    b ≤ a ∧ b ∈ Ioo 1.44 1.45 ∧ a ∈ Ioo 4.40 4.42 ∧
      twoRatioCost a b ∈ Ioo 7.93 7.935 ∧
      ∀ u v : ℝ, b ≤ u → b ≤ v → twoRatioCost a b ≤ twoRatioCost u v ∧
        (twoRatioCost u v ≤ twoRatioCost a b → u = a ∧ v = b)

end WantedExt.Biology.ComputationalBiology.CascadingBloomMemoryOptimaWanted
