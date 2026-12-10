/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Embeddability of equal-input Markov matrices

A real $d \times d$ Markov matrix $M$ is *embeddable* if $M = e^Q$ for a Markov generator $Q$, a
matrix with nonnegative off-diagonal entries and zero row sums. For a row $(c_1, \dots, c_d)$ of
nonnegative numbers with parameter sum $c = c_1 + \dots + c_d$, the equal-input matrix is
$M_C = (1 - c)\,\mathbb{1} + C$, where $C$ is the matrix whose rows all equal $(c_1, \dots, c_d)$.
This module defines both and states the results of Baake and Sumner on the embeddability of
equal-input matrices in every dimension: necessary conditions for embeddability, the structure of
$M_C$, its embeddability with an equal-input generator, the dichotomy between even and odd
dimensions, the monoid of embeddable equal-input matrices, and a characterization of equal-input
generators.

## Main definitions

* `IsEmbeddable M`: the real square matrix `M` is the exponential of a Markov generator
  (`ProbabilityTheory.IsRateMatrix`).
* `equalInputMatrix c`: the equal-input matrix $M_C$ of the row `c`.

## Main statements

* `equalInput_embeddability`: the necessary conditions, the structure of $M_C$, and, for $d \ge 2$,
  the four items and the closing statement of the theorem on equal-input embeddability.

## Implementation notes

Matrices are real, indexed by `Fin d`, and `NormedSpace.exp` is the matrix exponential. A spectrum
is that of the complexified matrix (`Matrix.map` by `Complex.ofReal`), as a subset of $\mathbb{C}$,
and the algebraic multiplicity of a real eigenvalue is its multiplicity as a root of the
characteristic polynomial. For $0 < c < 1$, the logarithm series
$\sum_{k \ge 1} (-1)^{k+1}(M_C-\mathbb{1})^k/k$ converges entrywise to the equal-input generator
in Eq. (10). For $c=0$ and nonnegative row parameters, $M_C=\mathbb{1}$ and the generator is zero.
An equal-input generator is a matrix $B - b\,\mathbb{1}$, where
$B$ has equal rows $(b_1, \dots, b_d)$ with $b_i \ge 0$ and $b = b_1 + \dots + b_d$. A Markov
matrix is a row-stochastic matrix (`Matrix.rowStochastic`).

The source states in its Theorem 4.6 that further embeddable equal-input matrices exist for odd
$d$, and exhibits one for $d = 3$ (Example 4.3). For every odd $d$, a circulant generator $Q$ whose
eigenvalues other than $0$ are $-s \pm i\pi$ (half of them with each sign) has nonnegative
off-diagonal entries for $s$ large, and
$e^Q = \mathbb{1} + (1 + e^{-s})\,(\tfrac1d E - \mathbb{1})$, with $E$ the matrix of ones, is a
constant-input matrix with $c = 1 + e^{-s} > 1$; this argument is not from the source.

## References

* M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020), 262–299,
  doi:10.1016/j.laa.2020.02.016 (not read); numbering of arXiv:1903.08736v2 (the version read):
  Proposition 2.1 (p. 2), and Section 4 (pp. 13–17): Fact 4.1, Eqs. (8)–(11), Proposition 4.2,
  Example 4.3, Lemma 4.5, Theorem 4.6, Corollaries 4.7 and 4.9.
-/

@[expose] public section

namespace WantedExt.Biology.EqualInputEmbeddingWanted

open ProbabilityTheory Polynomial

/-- **Embeddable Markov matrix.** A real $d \times d$ matrix $M$ is *embeddable* if $M = e^Q$ for
a Markov generator $Q$: a real $d \times d$ matrix whose off-diagonal entries are nonnegative and
whose rows sum to $0$. Then $M$ is the transition matrix at time $1$ of the time-homogeneous
continuous-time Markov chain with generator $Q$, whose transition matrix at time $t \ge 0$ is
$e^{tQ}$.

Source: M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020),
262–299 (not read); numbering of arXiv:1903.08736v2 (the version read), Section 2, p. 2. -/
def IsEmbeddable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ Q : Matrix (Fin d) (Fin d) ℝ, IsRateMatrix Q ∧ NormedSpace.exp Q = M

/-- **Equal-input matrix of a row.** For a row $(c_1, \dots, c_d)$ of real numbers with parameter
sum $c = c_1 + \dots + c_d$, the real $d \times d$ matrix $M_C = (1 - c)\,\mathbb{1} + C$, where
$\mathbb{1}$ is the identity matrix and $C$ is the matrix whose $d$ rows all equal
$(c_1, \dots, c_d)$.

Source: M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020),
262–299 (not read); numbering of arXiv:1903.08736v2 (the version read), Section 4, Eq. (8). -/
def equalInputMatrix {d : ℕ} (c : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - ∑ i, c i) • (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.of fun _ j => c j

/-- **Equal-input embeddability in every dimension.** Matrices are real and $d \times d$; for a
row $(c_1, \dots, c_d)$, $C$ is the matrix whose rows all equal it, $c = c_1 + \dots + c_d$ is its
parameter sum, and $M_C = (1 - c)\,\mathbb{1} + C$ (`equalInputMatrix`). A Markov matrix has
nonnegative entries and rows summing to $1$; a Markov generator has nonnegative off-diagonal
entries and rows summing to $0$; an equal-input generator is a matrix $B - b\,\mathbb{1}$ with $B$
the matrix whose rows all equal a row $(b_1, \dots, b_d)$ of nonnegative numbers and
$b = b_1 + \dots + b_d$. Spectra are those of the matrices as complex matrices, and the algebraic
multiplicity of a real number is its multiplicity as a root of the characteristic polynomial.

*Necessary conditions.* For every $d$ and every Markov generator $Q$, the matrix $M = e^Q$
satisfies: $\sigma(M) = e^{\sigma(Q)}$; $0 < \det M \le 1$, and $\det M = 1$ only for
$M = \mathbb{1}$; every eigenvalue $\lambda \ne 1$ of $M$ has $|\lambda| < 1$; and every negative
real number has even algebraic multiplicity for $M$.

*Equal-input matrices.* For every $d$ and every row of nonnegative numbers, $C^2 = cC$; $M_C$ is a
Markov matrix when $c \le 1 + c_i$ for all $i$; the entry of $M_C$ in row $i$ and column $j \ne i$
is $c_j$, which depends only on $j$; and for $d \ge 1$ the characteristic polynomial of $M_C$ is
$(X - 1)(X - (1 - c))^{d-1}$, so its spectrum is $\{1, 1 - c, \dots, 1 - c\}$.

*Theorem.* Let $d \ge 2$, and let $M_C$ be a Markov matrix ($c_i \ge 0$ and $c \le 1 + c_i$ for
all $i$).

1. $M_C = e^Q$ for an equal-input generator $Q$ if and only if $c < 1$. Two equal-input generators
   $Q$, $Q'$ with $e^Q = e^{Q'} = M_C$ are equal; for $c = 0$ such a $Q$ is $0$, and for
   $0 < c < 1$ the logarithm series $\sum_{k \ge 1} (-1)^{k+1} (M_C - \mathbb{1})^k / k$ converges
   to $-\frac{\log(1 - c)}{c}\,(C - c\,\mathbb{1})$, which is such a $Q$.
2. For $d$ even, $M_C$ is embeddable if and only if $c < 1$.
3. For $d$ odd, some $M_C$ with $c \ge 1$ is embeddable, and every embeddable $M_C$ with $c \ge 1$
   has $c > 1$, and $1 - c$ is a negative eigenvalue of $M_C$ of algebraic multiplicity $d - 1$,
   which is even.
4. The embeddable matrices $M_C$ with $c_i \ge 0$ and $c < 1$ form a monoid under multiplication:
   it contains $\mathbb{1}$ and is closed under products. Its positive elements, those with all
   entries positive, are closed under products and form a two-sided ideal in it: $MN$ and $NM$ are
   positive for $M$ positive and $N$ in the monoid.

Moreover, for $d \ge 2$, a Markov generator $Q$ with $Q^2 = -sQ$ for some $s > 0$ has $0$ as a
simple root of its characteristic polynomial if and only if $Q = B - s\,\mathbb{1}$ with $B$ the
matrix whose rows all equal a row $(b_1, \dots, b_d)$ of nonnegative numbers with
$b_1 + \dots + b_d = s$, an equal-input generator with parameter sum $s$.

Source: M. Baake and J. Sumner, *Notes on Markov embedding*, Linear Algebra Appl. 594 (2020),
262–299 (not read); numbering of arXiv:1903.08736v2 (the version read): Proposition 2.1 (1)–(4)
(p. 2); Section 4 (pp. 13–17): Fact 4.1, Eqs. (8)–(11), Proposition 4.2, Lemma 4.5, Theorem 4.6,
Corollaries 4.7 and 4.9.

Source's version: the source states the characteristic polynomial through the spectrum
$\{0, \dots, 0, c\}$ of $C$, and states item 3 in Theorem 4.6 for odd $d$, exhibiting an
embeddable $M_C$ with $c > 1$ for $d = 3$ only (Example 4.3). -/
public theorem_wanted equalInput_embeddability (d : ℕ) :
    (∀ Q : Matrix (Fin d) (Fin d) ℝ, IsRateMatrix Q →
      spectrum ℂ ((NormedSpace.exp Q).map Complex.ofReal) =
          Complex.exp '' spectrum ℂ (Q.map Complex.ofReal) ∧
        0 < (NormedSpace.exp Q).det ∧ (NormedSpace.exp Q).det ≤ 1 ∧
        ((NormedSpace.exp Q).det = 1 → NormedSpace.exp Q = 1) ∧
        (∀ μ ∈ spectrum ℂ ((NormedSpace.exp Q).map Complex.ofReal), μ ≠ 1 → ‖μ‖ < 1) ∧
        ∀ μ : ℝ, μ < 0 → Even ((NormedSpace.exp Q).charpoly.rootMultiplicity μ)) ∧
    (∀ c : Fin d → ℝ, (∀ i, 0 ≤ c i) →
      (Matrix.of fun (_ : Fin d) j => c j) * (Matrix.of fun (_ : Fin d) j => c j) =
          (∑ i, c i) • (Matrix.of fun (_ : Fin d) j => c j) ∧
        ((∀ i, ∑ j, c j ≤ 1 + c i) → equalInputMatrix c ∈ Matrix.rowStochastic ℝ (Fin d)) ∧
        (∀ i j, i ≠ j → equalInputMatrix c i j = c j) ∧
        (1 ≤ d → (equalInputMatrix c).charpoly = (X - C 1) * (X - C (1 - ∑ i, c i)) ^ (d - 1))) ∧
    (2 ≤ d →
      (∀ c : Fin d → ℝ, (∀ i, 0 ≤ c i) → (∀ i, ∑ j, c j ≤ 1 + c i) →
        ((∃ b : Fin d → ℝ, (∀ i, 0 ≤ b i) ∧
            NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) =
              equalInputMatrix c) ↔ ∑ i, c i < 1) ∧
        (∀ b b' : Fin d → ℝ, (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ b' i) →
          NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) =
            equalInputMatrix c →
          NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b' j) - (∑ i, b' i) • 1) =
            equalInputMatrix c →
          (Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1 =
            (Matrix.of fun (_ : Fin d) j => b' j) - (∑ i, b' i) • 1) ∧
        (∑ i, c i = 0 → ∀ b : Fin d → ℝ, (∀ i, 0 ≤ b i) →
          NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) =
            equalInputMatrix c →
          (Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1 = 0) ∧
        (0 < ∑ i, c i → ∑ i, c i < 1 →
          HasSum (fun k : ℕ => ((-1 : ℝ) ^ k / ((k : ℝ) + 1)) • (equalInputMatrix c - 1) ^ (k + 1))
              (-(Real.log (1 - ∑ i, c i) / ∑ i, c i) •
                ((Matrix.of fun (_ : Fin d) j => c j) - (∑ i, c i) • 1)) ∧
            ∀ b : Fin d → ℝ, (∀ i, 0 ≤ b i) →
              NormedSpace.exp ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) =
                equalInputMatrix c →
              (Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1 =
                -(Real.log (1 - ∑ i, c i) / ∑ i, c i) •
                  ((Matrix.of fun (_ : Fin d) j => c j) - (∑ i, c i) • 1))) ∧
      (Even d → ∀ c : Fin d → ℝ, (∀ i, 0 ≤ c i) → (∀ i, ∑ j, c j ≤ 1 + c i) →
        (IsEmbeddable (equalInputMatrix c) ↔ ∑ i, c i < 1)) ∧
      (Odd d →
        (∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ (∀ i, ∑ j, c j ≤ 1 + c i) ∧ 1 ≤ ∑ i, c i ∧
          IsEmbeddable (equalInputMatrix c)) ∧
        ∀ c : Fin d → ℝ, (∀ i, 0 ≤ c i) → (∀ i, ∑ j, c j ≤ 1 + c i) →
          IsEmbeddable (equalInputMatrix c) → 1 ≤ ∑ i, c i →
          1 < ∑ i, c i ∧ 1 - ∑ i, c i < 0 ∧
            (equalInputMatrix c).charpoly.rootMultiplicity (1 - ∑ i, c i) = d - 1 ∧
            Even ((equalInputMatrix c).charpoly.rootMultiplicity (1 - ∑ i, c i))) ∧
      (let E : Set (Matrix (Fin d) (Fin d) ℝ) := {M | IsEmbeddable M ∧
          ∃ c : Fin d → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i, c i < 1 ∧ M = equalInputMatrix c}
        let P : Set (Matrix (Fin d) (Fin d) ℝ) := {M | M ∈ E ∧ ∀ i j, 0 < M i j}
        1 ∈ E ∧ (∀ M ∈ E, ∀ N ∈ E, M * N ∈ E) ∧ (∀ M ∈ P, ∀ N ∈ P, M * N ∈ P) ∧
          ∀ M ∈ P, ∀ N ∈ E, M * N ∈ P ∧ N * M ∈ P) ∧
      ∀ (Q : Matrix (Fin d) (Fin d) ℝ) (s : ℝ), IsRateMatrix Q → 0 < s → Q * Q = -s • Q →
        (Q.charpoly.rootMultiplicity 0 = 1 ↔
          ∃ b : Fin d → ℝ, (∀ i, 0 ≤ b i) ∧ ∑ i, b i = s ∧
            Q = (Matrix.of fun (_ : Fin d) j => b j) - s • 1))

/-! ### Examples -/

-- The equal-input matrix of the zero row is the identity.
example : equalInputMatrix (fun _ : Fin 3 => (0 : ℝ)) = 1 := by
  ext i j
  simp [equalInputMatrix]

-- The equal-input matrix of the row `(1 / 4, 1 / 4)` in dimension `2`.
example : equalInputMatrix ![(1 / 4 : ℝ), 1 / 4] = !![3 / 4, 1 / 4; 1 / 4, 3 / 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [equalInputMatrix, Fin.sum_univ_two]

-- The identity matrix is embeddable, as the exponential of the zero generator.
example (d : ℕ) : IsEmbeddable (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨0, ⟨fun _ _ _ => le_rfl, fun _ => by simp⟩, NormedSpace.exp_zero⟩

-- An equal-input generator is a Markov generator.
example (d : ℕ) (b : Fin d → ℝ) (hb : ∀ i, 0 ≤ b i) :
    IsRateMatrix ((Matrix.of fun (_ : Fin d) j => b j) - (∑ i, b i) • 1) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · simp [Matrix.one_apply_ne hij, hb j]
  · simp [Finset.sum_sub_distrib, Matrix.one_apply]

end WantedExt.Biology.EqualInputEmbeddingWanted
