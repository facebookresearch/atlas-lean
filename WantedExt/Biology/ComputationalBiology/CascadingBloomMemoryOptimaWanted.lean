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
hash functions is made. The extra constraint is stated in `twoRatioCost_oneHash_minimum` only;
`twoRatioCost` and `twoRatioCost_unrestricted_infimum` do not impose it.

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

/-- The uniform-ratio infinite-cascade memory estimate, in bits per node, with six non-node
extensions per node: `r (1 + 6 c^r) / (1 - c^r)`, where `c = fpBase = (1 / 2) ^ log 2`. Its
intended domain is `r > 0`, where `hasSum_filterBits_const` identifies it with the memory series.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, "Memory and time usage", equation (3), with `c` exact
instead of rounded to 0.6185. -/
noncomputable def uniformCost (r : ℝ) : ℝ :=
  (1 + 6 * fpBase ^ r) * r / (1 - fpBase ^ r)

/-- The infinite-cascade memory estimate, in bits per node, with six non-node extensions per node,
when the first filter has ratio `a` and every later filter has ratio `b`:
`a + b (6 c^a + c^b) / (1 - c^b)`, where `c = fpBase = (1 / 2) ^ log 2`. Its intended domain is
`a, b > 0`; for `b > 0`, `hasSum_filterBits_two` identifies it with the memory series.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, "Using different values of r for different filters",
equation (4), specialized to one ratio after the first filter, with `c` exact. -/
noncomputable def twoRatioCost (a b : ℝ) : ℝ :=
  a + b * (6 * fpBase ^ a + fpBase ^ b) / (1 - fpBase ^ b)

/-- The first ratio `log (6 A b / (1 - c^b)) / A` attached to a later ratio `b`, where
`c = fpBase = (1 / 2) ^ log 2` and `A = -log c = (log 2) ^ 2`. The wanted statements
`twoRatioCost_unrestricted_infimum` and `twoRatioCost_oneHash_minimum` pair it with `b` as the
two ratios of `twoRatioCost`.

Source: introduced here for equation (4) of Salikhov, Sacomoto and Kucherov, Algorithms for
Molecular Biology 9 (2014), 2, https://doi.org/10.1186/1748-7188-9-2; the source gives only a
numerical optimum. -/
noncomputable def bestFirstRatio (b : ℝ) : ℝ :=
  Real.log (6 * (-Real.log fpBase) * b / (1 - fpBase ^ b)) / (-Real.log fpBase)

/-- The number `(log 6 + 2) / A`, where `A = -log c = (log 2) ^ 2` and
`c = fpBase = (1 / 2) ^ log 2`. The wanted statement `twoRatioCost_unrestricted_infimum` says
that it is the unattained infimum of `twoRatioCost` over pairs of positive ratios.

Source: introduced here for equation (4) of Salikhov, Sacomoto and Kucherov, Algorithms for
Molecular Biology 9 (2014), 2, https://doi.org/10.1186/1748-7188-9-2; it is not the 7.93-bit
minimum that the source reports. -/
noncomputable def unrestrictedLimit : ℝ :=
  (Real.log 6 + 2) / (-Real.log fpBase)

/-- **Uniform memory optimum.** Let `C(r) = r (1 + 6 c^r) / (1 - c^r)` (`uniformCost`), where
`c = fpBase = (1 / 2) ^ log 2`. There is a ratio `r` in `(5.46, 5.47)` with `C(r)` in
`(8.45, 8.455)` such that `C(r) ≤ C(s)` for every `s > 0`, and every `s > 0` with `C(s) ≤ C(r)`
equals `r`: `r` is the unique minimizer of `C` on the positive reals.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, "Memory and time usage", the minimum stated after
equation (3), at `r = 5.464` with 8.45 bits, for `c` rounded to 0.6185. The source does not
prove this statement, its intervals for the exact `c`, or the uniqueness. -/
theorem_wanted uniformCost_unique_minimum :
    ∃ r : ℝ, r ∈ Ioo 5.46 5.47 ∧ uniformCost r ∈ Ioo 8.45 8.455 ∧
      ∀ s : ℝ, 0 < s → uniformCost r ≤ uniformCost s ∧
        (uniformCost s ≤ uniformCost r → s = r)

/-- **The unrestricted two-ratio objective has an infimum, not a minimum.** Let
`c = fpBase = (1 / 2) ^ log 2` and `A = -log c`. Write `C(a, b) = a + b (6 c^a + c^b) / (1 - c^b)`
(`twoRatioCost`), `a(b) = log (6 A b / (1 - c^b)) / A` (`bestFirstRatio`) and
`L = (log 6 + 2) / A` (`unrestrictedLimit`). Then `L` lies in `(7.892, 7.893)`, `L < C(a, b)`
for all `a, b > 0`, `a(b) > 0` for every `b > 0`, `C(a(b), b)` tends to `L` as `b` tends to `0`
from above, and no pair `a, b > 0` has `C(a, b) ≤ C(u, v)` for all `u, v > 0`.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, equation (4), with one ratio after the first filter. The
source does not prove this statement: it reports a minimum of 7.93 bits, at `r₁ = 4.41` and
`rᵢ = 1.44` for `i > 1`, and states no lower bound on the ratios. -/
theorem_wanted twoRatioCost_unrestricted_infimum :
    unrestrictedLimit ∈ Ioo 7.892 7.893 ∧
      (∀ a b : ℝ, 0 < a → 0 < b → unrestrictedLimit < twoRatioCost a b) ∧
      (∀ b : ℝ, 0 < b → 0 < bestFirstRatio b) ∧
      Tendsto (fun b : ℝ => twoRatioCost (bestFirstRatio b) b) (𝓝[>] 0)
        (𝓝 unrestrictedLimit) ∧
      ¬ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        ∀ u v : ℝ, 0 < u → 0 < v → twoRatioCost a b ≤ twoRatioCost u v

/-- **At least one optimal hash per filter gives the reported two-ratio values.** Let
`c = fpBase = (1 / 2) ^ log 2`, `A = -log c`, `C(u, v) = u + v (6 c^u + c^v) / (1 - c^v)`
(`twoRatioCost`), `b = 1 / log 2` and `a = log (6 A b / (1 - c^b)) / A` (`bestFirstRatio b`).
Then `b ≤ a`, so both ratios meet the constraint `r log 2 ≥ 1` that the optimal hash count
`r log 2` is at least one; `b ∈ (1.44, 1.45)`, `a ∈ (4.40, 4.42)` and `C(a, b) ∈ (7.93, 7.935)`;
and `C(a, b) ≤ C(u, v)` for all `u, v ≥ b`, where `C(u, v) ≤ C(a, b)` forces `(u, v) = (a, b)`.
The hash counts `r log 2` are real numbers here, not integers.

Source: Salikhov, Sacomoto and Kucherov, Algorithms for Molecular Biology 9 (2014), 2,
https://doi.org/10.1186/1748-7188-9-2, equation (4) and the values after it (`r₁ = 4.41`,
`rᵢ = 1.44` for `i > 1`, 7.93 bits), and "Preliminaries", where `r log 2` is the optimal hash
count. The source does not prove this statement and does not state the constraint. -/
theorem_wanted twoRatioCost_oneHash_minimum :
    let b : ℝ := 1 / Real.log 2
    let a := bestFirstRatio b
    b ≤ a ∧ b ∈ Ioo 1.44 1.45 ∧ a ∈ Ioo 4.40 4.42 ∧
      twoRatioCost a b ∈ Ioo 7.93 7.935 ∧
      ∀ u v : ℝ, b ≤ u → b ≤ v → twoRatioCost a b ≤ twoRatioCost u v ∧
        (twoRatioCost u v ≤ twoRatioCost a b → u = a ∧ v = b)

end WantedExt.Biology.ComputationalBiology.CascadingBloomMemoryOptimaWanted
