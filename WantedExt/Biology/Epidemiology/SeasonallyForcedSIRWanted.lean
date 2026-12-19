/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SeasonallyForcedSIR

/-!
# Periodic solutions of the periodically forced SIR model

Statements about the model of `Domains.Biology.Epidemiology.SeasonallyForcedSIR`:

* `exists_positive_periodic_solution`: if `R₀ = β̄ / (γ + μ) > 1`, the model has a `T`-periodic
  solution all of whose components are positive;
* `tendsto_diseaseFree_of_R₀_le_one`: if `R₀ ≤ 1`, every solution with nonnegative initial
  fractions tends to the disease-free state `(1, 0, 0)`; so there is no positive periodic solution
  and Katriel (Section 1) concludes that `R₀ > 1` is necessary and sufficient for one.

Not stated here: the subharmonic or chaotic behaviour of typical trajectories (Section 1 (ii)),
the instability of the periodic solution in such ranges and its computation by a Galerkin scheme
(Section 3), which the page mentions without a precise statement.

## References

* G. Katriel, *Existence of periodic solutions for the periodically forced SIR model*,
  arXiv:1307.5050, <https://doi.org/10.48550/arXiv.1307.5050>; Journal of Mathematical Sciences 201
  (2014), 335–342, <https://doi.org/10.1007/s10958-014-1993-x>: Section 1.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SeasonallyForcedSIRWanted

open Filter Topology
open Domains.Biology.Epidemiology.SeasonallyForcedSIR

/-- **A positive periodic solution exists when `R₀ > 1`.** For parameters in their ranges
(`Params.IsValid`: `μ, γ, T > 0` and `β` a positive continuous `T`-periodic function) with
`R₀ = β̄ / (γ + μ) > 1`, where `β̄` is the mean contact rate, the periodically forced SIR model has
a `T`-periodic solution `(S, I, R)` on `[0, ∞)`, `S (t + T) = S t` and likewise for `I` and `R`,
all of whose components are positive.

Source: Katriel (arXiv:1307.5050), Section 1, Theorem 1. -/
public theorem_wanted exists_positive_periodic_solution (p : Params) (hp : p.IsValid)
    (hR : 1 < p.R₀) :
    ∃ S I R : ℝ → ℝ, p.IsSolution S I R ∧
      (∀ t, 0 ≤ t → S (t + p.T) = S t ∧ I (t + p.T) = I t ∧ R (t + p.T) = R t) ∧
      ∀ t, 0 ≤ t → 0 < S t ∧ 0 < I t ∧ 0 < R t

/-- **All solutions tend to the disease-free state when `R₀ ≤ 1`.** For parameters in their ranges
with `R₀ ≤ 1`, every solution `(S, I, R)` whose initial fractions are nonnegative and sum to `1`
satisfies `S t → 1`, `I t → 0` and `R t → 0` as `t → ∞`. In particular no solution with positive
components is periodic.

Source: Katriel (arXiv:1307.5050v1), Section 1, observation (i), which asserts that all solutions
tend to the disease-free state for `R₀ ≤ 1` and cites Ma and Ma, *Epidemic threshold conditions
for seasonally forced SEIR models*, Math. Biosci. Eng. 3 (2006), 161–172,
<https://doi.org/10.3934/mbe.2006.3.161>, whose Theorem 2 proves `I t → 0` for `R₀ < 1`.
Neither source proves the case `R₀ = 1` or the limits of `S` and `R`. -/
public theorem_wanted tendsto_diseaseFree_of_R₀_le_one (p : Params) (hp : p.IsValid)
    (hR : p.R₀ ≤ 1) (S I R : ℝ → ℝ) (hsol : p.IsSolution S I R) (hS : 0 ≤ S 0) (hI : 0 ≤ I 0)
    (hR₀ : 0 ≤ R 0) (hsum : S 0 + I 0 + R 0 = 1) :
    Tendsto S atTop (𝓝 1) ∧ Tendsto I atTop (𝓝 0) ∧ Tendsto R atTop (𝓝 0)

end WantedExt.Biology.Epidemiology.SeasonallyForcedSIRWanted
