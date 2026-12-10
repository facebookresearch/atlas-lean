/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorMutatorEquilibria
public import Mathlib.Probability.Notation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
import Batteries.Util.ProofWanted

/-!
# Deferred statements on the equilibria of the replicator–mutator dynamics

`Domains.Biology.Dynamics.ReplicatorMutatorEquilibria` maps the interior equilibria of the
`d`-player two-strategy replicator–mutator dynamics bijectively onto the positive roots of a
polynomial of degree at most `d + 1`, counts them with Descartes' rule of signs, and settles the
two-player social dilemmas. This module states Avendaño's exact count of the positive roots of a
real polynomial `P` by the sign changes of `(X + 1) ^ n * P`, and the expected number of
equilibria in random games.

Avendaño's count implies that `(X + 1) ^ n * P` has nonnegative coefficients for all large `n`
whenever `P` has no positive root and a positive leading coefficient, a form of Pólya's theorem on
positive polynomials. The random-game formula is the Edelman–Kostlan formula for the expected
number of positive roots of a Gaussian polynomial.

## References

* M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator equation in
  deterministic and random games*, Dynamic Games and Applications 10 (2020) 641–663, Theorem 2.7,
  Corollary 2.8, Theorem 3.1 and Propositions 3.2 and 3.3 in the numbering of
  arXiv:1904.09805v2.
* M. Avendaño, *Descartes' rule of signs is exact!*, Journal of Algebra 324 (2010) 2884–2892, as
  credited there for Theorem 2.7.
-/

@[expose] public section

open Finset Polynomial MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.ReplicatorMutatorEquilibria

open Domains.Biology.Dynamics.ReplicatorMutator

/-- **Avendaño's exact count of positive roots.** For a nonzero real polynomial `P`, there is `N`
such that for every `n ≥ N` the number of sign changes of the coefficients of `(X + 1) ^ n * P`,
zero coefficients disregarded, equals the number of positive roots of `P` counted with
multiplicity.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2020) 641–663,
Theorem 2.7(ii) in the numbering of arXiv:1904.09805v2, which states that for a nonzero real
polynomial these numbers of sign changes decrease monotonically to the number of positive roots
counted with multiplicity, and credits M. Avendaño, *Descartes' rule of signs is exact!*, Journal
of Algebra 324 (2010) 2884–2892, for it. The source does not prove it. -/
theorem_wanted signVariations_X_add_one_pow_mul_eventually_eq (P : Polynomial ℝ) (hP : P ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (((X : Polynomial ℝ) + 1) ^ n * P).signVariations = P.roots.countP (0 < ·)

/-- **Expected number of equilibria in a random game.** Let the payoffs `a k` and `b k`,
`k < d`, be independent standard Gaussian random variables, let `c k` be the coefficients of the
equilibrium polynomial of the `d`-player two-strategy replicator–mutator dynamics for a real
`q`, and write

  `M t = ∑_{k,l} cov (c k) (c l) * t ^ (k + l)`,
  `B t = ∑_{k,l} k * cov (c k) (c l) * t ^ (k - 1 + l)`,
  `A t = ∑_{k,l} k * l * cov (c k) (c l) * t ^ (k - 1 + l - 1)`,

the value at `x = y = t` of `H`, of `∂H/∂x` and of `∂²H/∂x∂y` for
`H x y = ∑_{k,l} cov (c k) (c l) * x ^ k * y ^ l`. Then the expected number of interior
equilibria, that is of distinct positive roots of the equilibrium polynomial, is

  `(1 / π) ∫_0^∞ sqrt (A t * M t - B t ^ 2) / M t dt`

for `q ≠ 1/2`, and one more than that for `q = 1/2`.

Source: M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator
equation in deterministic and random games*, Dynamic Games and Applications 10 (2020) 641–663,
Theorem 3.1 and Propositions 3.2 and 3.3 in the numbering of arXiv:1904.09805v2, which derive
the formula from the Edelman–Kostlan expected number of real roots for a mutation probability
`0 ≤ q ≤ 1/2` and do not consider other values of `q`. For `q = 1/2` the source writes the kernel
through the cofactor `t A + B` of a diagonal covariance; the two integrands agree away from
`t = 1`, where `P = (t - 1) (t A + B)/2`, and the form here is the covariance of the coefficients
`c k`, which the source does not state in this form. -/
theorem_wanted expected_card_equilibria_gaussian {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : ℕ) (hd : 2 ≤ d) (q : ℝ) (a b : ℕ → Ω → ℝ)
    (hlaw : ∀ k < d, HasLaw (a k) (gaussianReal 0 1) P ∧ HasLaw (b k) (gaussianReal 0 1) P)
    (hindep : iIndepFun (fun p : {k : ℕ // k < d} × Bool =>
      if p.2 then a p.1.1 else b p.1.1) P)
    (c : ℕ → Ω → ℝ)
    (hc : ∀ k ω, c k ω =
      (equilibriumPoly d q (fun j => a j ω) (fun j => b j ω)).coeff k)
    (M B A : ℝ → ℝ)
    (hM : ∀ t, M t = ∑ k ∈ range (d + 2), ∑ l ∈ range (d + 2),
      cov[c k, c l; P] * t ^ (k + l))
    (hB : ∀ t, B t = ∑ k ∈ range (d + 2), ∑ l ∈ range (d + 2),
      (k : ℝ) * cov[c k, c l; P] * t ^ (k - 1 + l))
    (hA : ∀ t, A t = ∑ k ∈ range (d + 2), ∑ l ∈ range (d + 2),
      (k : ℝ) * (l : ℝ) * cov[c k, c l; P] * t ^ (k - 1 + (l - 1)))
    (N : Ω → ℝ)
    (hN : ∀ ω, N ω =
      (((equilibriumPoly d q (fun j => a j ω) (fun j => b j ω)).roots.toFinset.filter
        (0 < ·)).card : ℝ)) :
    P[N] = (if q = 1 / 2 then 1 else 0) +
      (1 / Real.pi) * ∫ t in Set.Ioi (0 : ℝ), Real.sqrt (A t * M t - B t ^ 2) / M t

end WantedExt.Biology.ReplicatorMutatorEquilibria
