/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The Bayesian probit identifies preference and similarity from binary choices

A Bayesian probit decision maker holds a standard Gaussian prior over the utilities of the
options, sees one noisy signal per option presented, and chooses the available option whose
posterior mean utility is largest. Phantom options are presented but not available: they
carry signals and so move the posterior, without being choosable.

`bayesianProbit_revealedPreferred_iff_and_revealedMoreSimilar_imp` states the source's
Proposition 2: binary choice frequencies reveal the utility order exactly, and a pair revealed
more similar than another has the larger error correlation.

The posterior mean is written in closed form rather than as a conditional expectation. With a
standard Gaussian prior on the utility vector and signal `X = u + ε` whose error has
covariance `Σ / p`, the pair `(u, X)` is jointly Gaussian with `Cov(u, X) = 1` and
`Var(X) = 1 + Σ / p`, so the posterior mean is the linear map `(1 + Σ / p)⁻¹` applied to the
signal; `posteriorMean` is that map. The signals themselves are drawn at the true utilities,
so their law is `multivariateGaussian μ (Σ / p)`.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], *Journal of Political
Economy* **127** (2019), no. 1, 419–457, §IV, pp. 429–431 (choice problems with phantom
options, stochastic choice functions, easier to compare, revealed preference, revealed
similarity), §V (the Bayesian probit and its formula (2), with the standard Gaussian prior
justified by its Proposition 1), and Proposition 2.
-/

@[expose] public section

namespace WantedExt.Economics.BayesianProbitWanted

open MeasureTheory ProbabilityTheory WithLp

variable {A : Type*} [DecidableEq A]

/-- The data of a Bayesian probit: a utility on options, a correlation function for the signal
errors and a precision.

The source's conditions are all carried here: `σ` is symmetric with unit diagonal, every
finite principal submatrix is positive definite — the source writes this as a positive
determinant for every finite `F ⊆ 𝒜` — and the precision is positive.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §V, the definition of
the Bayesian probit. -/
structure Probit (A : Type*) where
  /-- The utility of each option. -/
  μ : A → ℝ
  /-- The correlation between the signal errors of two options. -/
  σ : A → A → ℝ
  /-- The precision of the signals; the error variance is `1 / p`. -/
  p : ℝ
  /-- The precision is positive. -/
  p_pos : 0 < p
  /-- The correlation function is symmetric. -/
  σ_symm : ∀ i j, σ i j = σ j i
  /-- Each option's signal error has unit correlation with itself. -/
  σ_diag : ∀ i, σ i i = 1
  /-- Every finite principal submatrix is positive definite. -/
  σ_posDef : ∀ F : Finset A, (Matrix.of fun i j : F => σ i j).PosDef

namespace Probit

variable (Q : Probit A)

/-- The covariance matrix of the signal errors on a finite set of options: `σ / p`.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §V: the errors are
jointly Gaussian with mean zero, variance `1 / p` and correlations `σ`. -/
noncomputable def errorCov (S : Finset A) : Matrix S S ℝ :=
  Matrix.of fun i j => Q.σ i j / Q.p

/-- The law of the signal vector on a finite set of options: Gaussian, centred at the true
utilities, with the error covariance.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §V, the signals
`X_i = μ_i + ε_i`. -/
noncomputable def signalLaw (S : Finset A) : Measure (EuclideanSpace ℝ S) :=
  multivariateGaussian (WithLp.toLp 2 fun i : S => Q.μ (i : A)) (Q.errorCov S)

/-- The posterior mean utilities given a signal vector, under the decision maker's standard
Gaussian prior: the linear map `(1 + σ / p)⁻¹`.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §V, formula (2), with
the standard Gaussian prior of its Proposition 1. -/
noncomputable def posteriorMean (S : Finset A) (x : EuclideanSpace ℝ S) : S → ℝ :=
  (((1 : Matrix S S ℝ) + Q.errorCov S)⁻¹).mulVec (fun i => x i)

/-- The signal vectors at which option `i` has the largest posterior mean among the available
options `N`. -/
def winsAt (i : A) (N S : Finset A) (hi : i ∈ S) : Set (EuclideanSpace ℝ S) :=
  {x | ∀ j : A, ∀ hj : j ∈ S, j ∈ N → Q.posteriorMean S x ⟨j, hj⟩ ≤ Q.posteriorMean S x ⟨i, hi⟩}

/-- The probability that the Bayesian probit chooses `i` from the choice problem `(N, M)`,
where `N` are the available options and `M` the phantom options; zero when `i` is not
available.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §V, the displayed
probability defining `P_{μ,σ,p}(i, N, M)`. -/
noncomputable def choiceProb (i : A) (N M : Finset A) : ℝ :=
  if hi : i ∈ N ∪ M then (Q.signalLaw (N ∪ M) (Q.winsAt i N (N ∪ M) hi)).toReal else 0

/-- Binary choice: the probability of `i` from the two-option problem with no phantom.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §IV, the notation
`P(i, {i, j})`. -/
noncomputable def binaryProb (i j : A) : ℝ := Q.choiceProb i {i, j} ∅

/-- `{i, j}` is *easier to compare* than `{k, l}`.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §IV. -/
def EasierToCompare (i j k l : A) : Prop :=
  |Q.binaryProb k l - 0.5| < |Q.binaryProb i j - 0.5|

/-- `i` is *revealed preferred* to `j`.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §IV. -/
def RevealedPreferred (i j : A) : Prop := 0.5 < Q.binaryProb i j

/-- `i` is *revealed weakly preferred* to `j`: `j` is not revealed preferred to `i`.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §IV. -/
def RevealedWeak (i j : A) : Prop := ¬ Q.RevealedPreferred j i

/-- `{i, j}` is *revealed more similar* than `{k, l}`: it is easier to compare, and the four
options are ordered `k ≿ i ≻ j ≿ l`.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], §IV. The source notes
that the weak relation is transitive here, which its Proposition 2 (i) gives. -/
def RevealedMoreSimilar (i j k l : A) : Prop :=
  Q.EasierToCompare i j k l ∧ Q.RevealedWeak k i ∧ Q.RevealedPreferred i j ∧ Q.RevealedWeak j l

/-- **Proposition 2 of the source.** For a Bayesian probit, binary choices reveal the utility
order exactly, and a pair revealed more similar than another has the larger error correlation.

The second part is a one-way implication in the source, and is stated as one here.

Both parts are restricted to distinct options, as the source's pairs `{i, j}` and `{k, l}`
are. The restriction is needed, not cosmetic: `{i, i}` is the one-option problem, in which `i`
is chosen with probability one, so without `i ≠ j` the first part would claim
`Q.μ i < Q.μ i`.

Source: P. Natenzon, [*Random choice and learning*][natenzon2019random], Proposition 2. -/
theorem_wanted bayesianProbit_revealedPreferred_iff_and_revealedMoreSimilar_imp
    (Q : Probit A) :
    (∀ i j : A, i ≠ j → (Q.RevealedPreferred i j ↔ Q.μ j < Q.μ i)) ∧
      (∀ i j k l : A, i ≠ j → k ≠ l →
        Q.RevealedMoreSimilar i j k l → Q.σ k l < Q.σ i j)

end Probit

end WantedExt.Economics.BayesianProbitWanted
