/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup

/-!
# Uniformization stability of a linear Markov model is equivalent to a Jordan algebra

Continuous-time Markov chains on `n` states (for example nucleotides), after
Cooper and Sumner: a linear Markov model is uniformization stable exactly when
the real span of its rate matrices is closed under the Jordan product.
-/

@[expose] public section

namespace WantedExt.Biology.UniformizationStabilityWanted

/-- The zero row-sum matrices `ℒₙ`: real `n × n` matrices whose entries in each
row sum to `0` (that is, `Q 1 = 0`). -/
def zeroRowSum (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Q | ∀ i, ∑ j, Q i j = 0}

/-- A Markov model `ℒ⁺` is any subset of the rate matrices `ℒₙ⁺`
(`ProbabilityTheory.IsRateMatrix`). -/
def IsMarkovModel (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  Lplus ⊆ {Q | ProbabilityTheory.IsRateMatrix Q}

/-- A Markov model is linear when it is the intersection of a linear subspace
`ℒ ⊆ ℒₙ` with the rate matrices: `ℒ⁺ = ℒ ∩ ℒₙ⁺`. -/
def IsLinearMarkovModel (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  IsMarkovModel n Lplus ∧
    ∃ L : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
      (L : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆ zeroRowSum n ∧
        Lplus = ((L : Set (Matrix (Fin n) (Fin n) ℝ)) ∩
          {Q | ProbabilityTheory.IsRateMatrix Q})

/-- A subspace of matrices is a Jordan algebra when it is closed under the
Jordan product `A ⊙ B = A * B + B * A`. -/
def IsJordanAlgebra (n : ℕ) (J : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ A B : Matrix (Fin n) (Fin n) ℝ, A ∈ J → B ∈ J → A * B + B * A ∈ J

/-- A Markov model is uniformization stable when, for every time `t ≥ 0` and
every rate matrix `Q` in the model, `e^(Qt) - Iₙ` is again a rate matrix in
the model, where `e^(Qt)` is the transition function
`ProbabilityTheory.ctmcTransition Q t`. -/
def IsUniformizationStable (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ)) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ Q ∈ Lplus,
    ∃ Qhat ∈ Lplus, ProbabilityTheory.ctmcTransition Q t - 1 = Qhat

/-- A linear Markov model `ℒ⁺` on `n` states is uniformization stable if and
only if the real span `span_ℝ(ℒ⁺)` is a Jordan algebra.

Source: L. Cooper and J. Sumner, "Uniformization stable Markov models and
their Jordan algebraic structure", SIAM J. Matrix Anal. Appl. 44(4) (2023)
1822–1851, https://doi.org/10.1137/22M1474527; preprint
arXiv:2105.03558, https://doi.org/10.48550/arXiv.2105.03558, Section 2
(Definitions 2.13, 2.15, 2.28; Lemmas 2.16, 2.17, 2.22; Theorem 2.29;
Example 2.30 in the preprint's numbering). -/
public theorem_wanted isUniformizationStable_iff_span_isJordanAlgebra
    (n : ℕ) (Lplus : Set (Matrix (Fin n) (Fin n) ℝ))
    (hlin : IsLinearMarkovModel n Lplus) :
    IsUniformizationStable n Lplus ↔ IsJordanAlgebra n (Submodule.span ℝ Lplus)

end WantedExt.Biology.UniformizationStabilityWanted
