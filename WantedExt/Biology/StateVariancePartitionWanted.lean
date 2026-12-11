/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FiniteConditioning
public import WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

@[expose] public section

namespace WantedExt.Biology.StateVariancePartitionWanted

open scoped Topology
open MathlibExt.Probability.FiniteConditioning (cellMean cellVar)
open WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted (pathWeight)

/-- **Variance partition into individual stochasticity and unobserved heterogeneity.**
For finitely many groups `G` and finitely many living stages `S`, a newborn chooses a
fixed group with probability `π k`, then an initial stage with conditional probability
`a k j`, and follows the absorbing chain whose transient matrix `U k` is entrywise
nonnegative, has column sums at most `1` and has spectral radius below `1`. The entry
`U k i j` is the probability of moving from `j` to `i`. The joint weight of a
group, initial stage and living-stage path is `π k * a k j * pathWeight (U k) j l`;
the group stays fixed, as in the block-diagonal joint chain, irrespective of whether
indices are ordered by group or stage.

For any real observable `ξ k j l` of the group, the initial stage and the path with
finite first and second moments, let `μ k` and `v k` be its group mean and variance.
Its cohort variance is the sum of `∑ k, π k * v k` (individual stochasticity among
individuals with the same stage-specific rates) and `∑ k, π k * (μ k - m) ^ 2`
(unobserved heterogeneity), where `m = ∑ k, π k * μ k`. The between-group term is
zero when all groups of positive mixing probability have the same mean.

Paths range over `List S`, so lifetimes need not have finite support. The
summability assumptions express the finite-moment condition. The finite
conditioning functionals are used only for the finite mixing distribution.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in
the life history of the southern fulmar", Journal of Animal Ecology (2018),
Eqs. (11)–(12) and (14).
https://doi.org/10.1111/1365-2656.12752. -/
public theorem_wanted variance_eq_individual_stochasticity_add_unobserved_heterogeneity
    {G S : Type*} [Fintype G] [Fintype S] [DecidableEq S]
    (π : G → ℝ) (a : G → S → ℝ) (U : G → Matrix S S ℝ)
    (ξ : G → S → List S → ℝ)
    (hπ0 : ∀ k, 0 ≤ π k) (hπsum : ∑ k, π k = 1)
    (ha0 : ∀ k j, 0 ≤ a k j) (hasum : ∀ k, ∑ j, a k j = 1)
    (hU0 : ∀ k i j, 0 ≤ U k i j)
    (hUsub : ∀ k j, ∑ i, U k i j ≤ 1)
    (hρ : ∀ k, spectralRadius ℂ ((U k).map (algebraMap ℝ ℂ)) < 1)
    (hfirst : ∀ k j, Summable (fun l => pathWeight (U k) j l * ξ k j l))
    (hsecond : ∀ k j, Summable (fun l => pathWeight (U k) j l * (ξ k j l) ^ 2)) :
    let μ : G → ℝ := fun k =>
      ∑ j, a k j * ∑' l : List S, pathWeight (U k) j l * ξ k j l
    let v : G → ℝ := fun k =>
      ∑ j, a k j * ∑' l : List S, pathWeight (U k) j l * (ξ k j l - μ k) ^ 2
    let m := cellMean π (fun _ => ()) μ ()
    let within := cellMean π (fun _ => ()) v ()
    let between := cellVar π (fun _ => ()) μ ()
    (∑ k, π k * ∑ j, a k j *
      ∑' l : List S, pathWeight (U k) j l * (ξ k j l - m) ^ 2) =
        within + between ∧
    m = ∑ k, π k * μ k ∧
    within = ∑ k, π k * v k ∧
    between = ∑ k, π k * (μ k - m) ^ 2 ∧
    (∀ c : ℝ, (∀ k, 0 < π k → μ k = c) → between = 0)

end WantedExt.Biology.StateVariancePartitionWanted
