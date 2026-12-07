/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Keogh's binary autocorrelation lower-bound conjecture
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.KeoghBinaryAutocorrelationLowerBoundWanted

open scoped BigOperators

/-- The aperiodic autocorrelation at shift `k` of the initial segment
`a 0, ..., a n`. -/
def autocorrelation (a : ℕ → ℤ) (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc k n, a j * a (j - k)

/-- Keogh's Problem 4.21: the nonzero aperiodic autocorrelations of every
finite binary sequence have total squared magnitude bounded below by a
positive absolute constant times the square of its degree. -/
def conjecture : Prop :=
  ∃ A : ℝ, 0 < A ∧
    ∀ n : ℕ, 0 < n →
      ∀ a : ℕ → ℤ, (∀ k ≤ n, a k = 1 ∨ a k = -1) →
        A * (n : ℝ) ^ 2 <
          ∑ k ∈ Finset.Icc 1 n, (autocorrelation a n k : ℝ) ^ 2

/--
The negation of `conjecture`, as a statement: for every `A > 0` there are `n > 0` and an integer
sequence `a` with `a k = 1 ∨ a k = -1` for every `k ≤ n` such that
`∑ k ∈ Finset.Icc 1 n, (autocorrelation a n k : ℝ) ^ 2 ≤ A * n ^ 2`.

`conjecture` is Problem 4.21 in W. K. Hayman and E. F. Lingham, *Research Problems in Function
Theory*, Fiftieth Anniversary Edition, Springer, 2019, Chapter 4, pp. 81–95, attributed there to F.
R. Keogh.

Jedwab (2005, abstract; quoted from the author's copy) writes that "the determination of the best
asymptotic merit factor is an unsolved problem in complex analysis proposed by Littlewood in the
1960s".

The unrefereed preprint OpenAI, "Asymptotically minimal maxima of real Littlewood polynomials" (23
September 2026), claims in its abstract: "We prove that the minimum possible maximum modulus on the
unit circle of a polynomial with N consecutive real coefficients in {-1, 1} is (1 + o(1))√N, as N
tends to infinity through all integers", and: "As a consequence, the largest binary merit factor at
length N tends to infinity through all integer lengths, disproving Turyn's conjecture" (abstract;
Corollary 8.1, §8, p. 22). The unrefereed preprint OpenAI, "Ultraflat real Littlewood polynomials"
(5 October 2026), claims in its abstract: "For every ε ∈ (0,1) and every sufficiently large integer
N, there is a polynomial of length N with coefficients in {-1, 1} whose modulus lies between
(1 − ε)√N and (1 + ε)√N everywhere on the unit circle."

The unrefereed preprint of E. H. el Abdalaoui, arXiv:2509.04212v1 (4 September 2025, p. 3), argues
the other way: for the polynomials of its type (1), `P_n(z) = n^(-1/2) ∑_{m=1}^n ε_m z^m` with
`ε_m = ±1`, it writes "Therefore, Erdös's conjectures [17],[18, Problem 22],[19] holds, that is,
there is a positive constant d such that for any polynomial P from type (1) we have ‖P‖₄ ≥ (1+d)".
The first OpenAI preprint writes (§1, p. 3): "The theorem implies flatness in every fixed finite L^p
modulus sense. This conflicts with nonflatness claims in preprints of el Abdalaoui [8, 10, 9]", its
[9] being arXiv:2509.04212v1, and says of the nonflatness criterion of that preprint's Theorem 1
(Appendix A.2, p. 24): "Without any restriction preventing a dominant coefficient, this criterion is
false."

Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition, Springer, 2019, Chapter 4, pp. 81–95, Problem 4.21,
https://doi.org/10.1007/978-3-030-25165-9_4; J. Jedwab, A survey of the merit factor problem for
binary sequences, in Sequences and Their Applications – SETA 2004, Lecture Notes in Comput. Sci.
3486, Springer, 2005, 30–55, https://doi.org/10.1007/11423461_2; OpenAI, Asymptotically minimal
maxima of real Littlewood polynomials, OpenAI Math Release preprint, 23 September 2026 (unrefereed),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Asymptotically-minimal-maxima-of-real-Littlewood-polynomials-September-23-2026/paper.pdf;
OpenAI, Ultraflat real Littlewood polynomials, OpenAI Math Release preprint, 5 October 2026
(unrefereed),
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Ultraflat-real-Littlewood-polynomials-October-5-2026/ultraflat-real-littlewood-polynomials.pdf;
E. H. el Abdalaoui, A generalization of Littlewood's L^α flat theorem, α > 0, arXiv:2509.04212v1 (4
September 2025, unrefereed), https://arxiv.org/abs/2509.04212v1.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.KeoghBinaryAutocorrelationLowerBoundWanted
