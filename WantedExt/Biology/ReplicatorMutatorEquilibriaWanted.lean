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

`Domains.Biology.Dynamics.ReplicatorMutatorEquilibria` reduces the interior equilibria of the
`d`-player two-strategy replicator–mutator dynamics to the positive roots of a polynomial of
degree `d + 1`, bounds their number by Descartes' rule of signs, and settles the two-player
social dilemmas. This module states what is left: the parity half of Descartes' rule, Avendaño's
exact count by sign changes of `(t + 1)^n P`, the stability of the two-player equilibria, and
the expected number of equilibria in random games.

## References

* M. H. Duong and T. A. Han, *On equilibrium properties of the replicator–mutator equation in
  deterministic and random games*, arXiv:1904.09805 (2019): Lemma 2.5, Theorem 2.7,
  Corollary 2.8, Section 2.2 and Propositions 3.2 and 3.3.
* M. Avendaño, *The number of roots of a lacunary bivariate polynomial on a line*, Journal of
  Symbolic Computation 45 (2010) 1223–1231, as cited there for Theorem 2.7.
-/

@[expose] public section

open Finset Polynomial MeasureTheory ProbabilityTheory

namespace WantedExt.Biology.ReplicatorMutatorEquilibria

open Domains.Biology.Dynamics.ReplicatorMutator

/-- **Parity in Descartes' rule of signs.** For a nonzero real polynomial, the number of
positive roots counted with multiplicity differs from the number of sign changes of the
coefficient sequence by an even number.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Lemma 2.5, which states the rule in
this form, citing it as classical. Mathlib's `Polynomial.roots_countP_pos_le_signVariations`
gives the inequality; the source does not prove the parity statement, and it is stated here. -/
theorem_wanted signVariations_sub_roots_countP_pos_even (P : Polynomial ℝ) (hP : P ≠ 0) :
    ∃ m : ℕ, P.signVariations = P.roots.countP (0 < ·) + 2 * m

/-- **Avendaño's exact count of positive roots.** For a nonzero real polynomial `P`, the number
of sign changes of the coefficients of `(X + 1) ^ n * P` is non-increasing in `n`, and for all
large `n` it equals the number of positive roots of `P` counted with multiplicity.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Theorem 2.7 and Corollary 2.8, which
credit M. Avendaño, Journal of Symbolic Computation 45 (2010) 1223–1231, for the theorem and
derive the count from it. The source gives no proof of Avendaño's theorem, which rests on
Pólya's theorem on polynomials positive on the positive half-line, and it is stated here. -/
theorem_wanted signVariations_mul_X_add_one_pow_eventually_eq (P : Polynomial ℝ) (hP : P ≠ 0) :
    (∀ m n : ℕ, m ≤ n →
        (((X : Polynomial ℝ) + 1) ^ n * P).signVariations ≤
          (((X : Polynomial ℝ) + 1) ^ m * P).signVariations) ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (((X : Polynomial ℝ) + 1) ^ n * P).signVariations = P.roots.countP (0 < ·)

/-- **Stability of the two-player social-dilemma equilibria.** In a two-player game with payoffs
`a₁₁ = 1`, `a₁₂ = S`, `a₂₁ = T` and `a₂₂ = 0` and a mutation probability `0 < q < 1/2`, in the
Snowdrift game (`2 ≥ T > 1 > S > 0`) and in the Harmony game (`1 > T ≥ 0`, `1 ≥ S > 0`) the
equilibrium `x = 0` is unstable and the interior equilibrium is stable: the derivative of the
replicator–mutator field is positive at `0` and negative at the interior equilibrium.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Section 2.2, which calls `x = 0`
unstable and the interior equilibrium stable in both games. The source gives no derivative
computation, and the statement is deferred here. -/
theorem_wanted deriv_replicatorMutatorField_two {q T S : ℝ} (hq0 : 0 < q) (hq : q < 1 / 2)
    (hgame : (T ≤ 2 ∧ 1 < T ∧ S < 1 ∧ 0 < S) ∨ (T < 1 ∧ 0 ≤ T ∧ S ≤ 1 ∧ 0 < S)) :
    0 < deriv (replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T)) 0 ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T) x = 0 →
        deriv (replicatorMutatorField 2 q (dilemmaRow S) (dilemmaCol T)) x < 0

/-- **Expected number of equilibria in a random game.** Let the payoffs `a k` and `b k`,
`k < d`, be independent standard Gaussian random variables, let `c k` be the coefficients of the
equilibrium polynomial of the `d`-player two-strategy replicator–mutator dynamics with mutation
probability `q`, and write

  `M t = ∑_{k,l} cov (c k) (c l) * t ^ (k + l)`,
  `B t = ∑_{k,l} k * cov (c k) (c l) * t ^ (k - 1 + l)`,
  `A t = ∑_{k,l} k * l * cov (c k) (c l) * t ^ (k - 1 + l - 1)`,

the value at `x = y = t` of `H`, of `∂H/∂x` and of `∂²H/∂x∂y` for
`H x y = ∑_{k,l} cov (c k) (c l) * x ^ k * y ^ l`. Then the expected number of interior
equilibria, that is of distinct positive roots of the equilibrium polynomial, is

  `(1 / π) ∫_0^∞ sqrt (A t * M t - B t ^ 2) / M t dt`

for `q ≠ 1/2`, and one more than that for `q = 1/2`.

Source: M. H. Duong and T. A. Han, arXiv:1904.09805 (2019), Theorem 3.1 and Propositions 3.2
and 3.3, which derive the formula from the Edelman–Kostlan expected number of real roots. The
Kac–Rice formula it rests on is not in the libraries, so the statement is deferred here. -/
theorem_wanted expected_card_equilibria_gaussian {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (d : ℕ) (hd : 2 ≤ d) (q : ℝ) (a b : ℕ → Ω → ℝ)
    (hlaw : ∀ k, HasLaw (a k) (gaussianReal 0 1) P ∧ HasLaw (b k) (gaussianReal 0 1) P)
    (hindep : iIndepFun (fun p : ℕ × Bool => if p.2 then a p.1 else b p.1) P)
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
