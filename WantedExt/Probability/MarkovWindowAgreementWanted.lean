/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
public import MathlibExt.Probability.ErgodicMarkovChain
public import MathlibExt.Probability.FiniteMarkovChain
public import MathlibExt.Probability.MarkovWindowAgreement
public import MathlibExt.Probability.MarkovWordCollision

/-!
# Collision probabilities for two independent finite Markov chains

The results here are statements awaiting proof. The deterministic bound on the powers of the
entrywise squared matrix is already proved in `MathlibExt.Probability.MarkovWordCollision`.
-/

@[expose] public section

namespace MathlibExt.Probability.MarkovWordCollision

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteMarkovChain
open scoped Matrix

universe u v

/-- **Agreement probabilities from the entrywise squared transition matrix.** Let `X` and `Y`
be finite Markov chains with the same transition probabilities `P`, taken independently by
using their product law. For `Q i j = (P.prob i j)²`, the probability that windows of `n + 1`
letters match is the sum over common first states `i` of the product of the two starting-state
masses times `(Q^n *ᵥ 1) i`. The matrix is squared entrywise *before* the matrix power is taken.

In particular, if both chains start at the same prescribed `i`, then their probability of
agreement at times `1, …, n` is `(Q^n *ᵥ 1) i`. No periodicity assumptions are needed for the
identity.

Source: R. Arratia and M. S. Waterman, *An Erdős–Rényi law with shifts*, Advances in Mathematics
55 (1985), 13–23, Theorem 3 and equation (9), p. 18, <https://doi.org/10.1016/0001-8708(85)90003-9>.
The sum displays the decomposition over the first states in that argument. -/
public theorem_wanted windowAgreementProbability_succ_eq_sum {Ω : Type u} {Ξ : Type v}
    [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ] {M : ℕ} (P : StochasticMatrix M)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : ℕ → Ω → Fin (M + 1)) (Y : ℕ → Ξ → Fin (M + 1))
    {ℱ : Filtration ℕ mΩ} {𝒢 : Filtration ℕ mΞ}
    (hX : IsFiniteMarkovChain X P ℱ μ) (hY : IsFiniteMarkovChain Y P 𝒢 ν)
    (s t n : ℕ) :
    let Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.of fun i j => (P.prob i j) ^ 2
    windowAgreementProbability μ ν X Y s t (n + 1) =
      ∑ i, μ.real {ω | X s ω = i} * ν.real {ω | Y t ω = i} *
        ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i

/-- **Uniform exponential bounds for agreement of independent finite Markov chains.** Let `P`
be primitive (irreducible and aperiodic), and let `Q i j = (P.prob i j)²`. The Perron root `r` of
`Q` is positive. There are constants `0 < c ≤ C` depending only on `P`: from any same prescribed
starting state, the probability of agreement for the next `n` transitions lies between `c * r^n`
and `C * r^n`. For any two starting times and initial laws, the probability of matching a whole
nonempty window of `n` letters is at most `(C / r) * r^n`. The loss of one power accounts for the
first letters, which have to agree before the transition bound applies.

The Perron root is specified by a strictly positive eigenvector and domination of the moduli of
all complex eigenvalues. No hypothesis `r < 1` is needed for these bounds, which include the
one-state chain. The constants are chosen before the sample spaces, chains and starting times.

Source: R. Arratia and M. S. Waterman, *An Erdős–Rényi law with shifts*, Advances in Mathematics
55 (1985), 13–23, Theorem 3, equation (9) and the upper-bound argument, pp. 18–19. The statement
isolates the window estimate, without the subsequent longest-match limit law. -/
public theorem_wanted windowAgreementProbability_exponential_bounds {M : ℕ}
    (P : StochasticMatrix M) (hP : P.toMatrix.IsPrimitive) :
    let Q : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := Matrix.of fun i j => (P.prob i j) ^ 2
    ∃ (r c C : ℝ) (a : Fin (M + 1) → ℝ), 0 < r ∧ 0 < c ∧ c ≤ C ∧
      (∀ i, 0 < a i) ∧ Q *ᵥ a = r • a ∧
      (∀ z : ℂ, Matrix.det (z • (1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) -
        Q.map Complex.ofReal) = 0 → ‖z‖ ≤ r) ∧
      ∀ (Ω : Type u) (Ξ : Type v) [mΩ : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
        (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        (X : ℕ → Ω → Fin (M + 1)) (Y : ℕ → Ξ → Fin (M + 1))
        (ℱ : Filtration ℕ mΩ) (𝒢 : Filtration ℕ mΞ),
        IsFiniteMarkovChain X P ℱ μ → IsFiniteMarkovChain Y P 𝒢 ν →
          (∀ (i : Fin (M + 1)) (n : ℕ),
            (X 0 =ᵐ[μ] fun _ => i) → (Y 0 =ᵐ[ν] fun _ => i) →
            c * r ^ n ≤ windowAgreementProbability μ ν X Y 1 1 n ∧
              windowAgreementProbability μ ν X Y 1 1 n ≤ C * r ^ n) ∧
          (∀ s t n : ℕ, 0 < n → windowAgreementProbability μ ν X Y s t n ≤ C / r * r ^ n)

end MathlibExt.Probability.MarkovWordCollision
