/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Variational.MeanField
public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.Distributions.Dirichlet
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace WantedExt.Biology.POMDPFreeEnergyWanted

open MeasureTheory ProbabilityTheory InformationTheory
open MathlibExt.Probability.FiniteDist (IsDist)
open scoped BigOperators ENNReal

/-- A likelihood matrix, written as a family of columns indexed by hidden states. -/
abbrev Likelihood (m n : ℕ) := Fin (m + 1) → Fin (n + 1) → ℝ

/-- Policy and hidden path over the positive horizon `T + 1`. -/
abbrev DiscreteLatent (m k T : ℕ) := Fin (k + 1) × (Fin (T + 1) → Fin (m + 1))

/-- Categorical initial, policy and transition laws, observed outcomes, and positive
Dirichlet parameters. Policy indices enumerate the given finite set of action sequences. -/
structure Model (m n k T : ℕ) where
  α : Likelihood m n
  initial : Fin (m + 1) → ℝ
  policy : Fin (k + 1) → ℝ
  transition : Fin T → Fin (k + 1) → Fin (m + 1) → Fin (m + 1) → ℝ
  t : ℕ
  ht : t ≤ T + 1
  observations : Fin t → Fin (n + 1)
  hα : ∀ s o, 0 < α s o
  hInitial : IsDist initial
  hPolicy : IsDist policy
  hTransition : ∀ τ π s, IsDist (transition τ π s)
  hInitialPos : ∀ s, 0 < initial s
  hPolicyPos : ∀ π, 0 < policy π
  hTransitionPos : ∀ τ π s s', 0 < transition τ π s s'

/-- Independent Dirichlet priors on the likelihood columns. -/
noncomputable def likelihoodPrior {m n k T : ℕ} (M : Model m n k T) :
    Measure (Likelihood m n) :=
  Measure.pi fun s => dirichletMeasure (M.α s)

/-- Reference measure: the continuous matrix prior times finite counting measure. -/
noncomputable def reference {m n k T : ℕ} (M : Model m n k T) :
    Measure (Likelihood m n × DiscreteLatent m k T) :=
  (likelihoodPrior M).prod Measure.count

/-- The observed joint density relative to the matrix prior and counting measure.
Index `0` is time one; transition `τ` connects `τ.castSucc` to `τ.succ`. -/
noncomputable def jointDensity {m n k T : ℕ} (M : Model m n k T)
    (A : Likelihood m n) (z : DiscreteLatent m k T) : ℝ :=
  M.policy z.1 * M.initial (z.2 0) *
    (∏ τ : Fin T, M.transition τ z.1 (z.2 τ.castSucc) (z.2 τ.succ)) *
    ∏ τ : Fin M.t, A (z.2 ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩) (M.observations τ)

/-- The unnormalized joint for the fixed observations. -/
noncomputable def observedJoint {m n k T : ℕ} (M : Model m n k T) :
    Measure (Likelihood m n × DiscreteLatent m k T) :=
  (reference M).withDensity fun z => ENNReal.ofReal (jointDensity M z.1 z.2)

/-- Mean-field factors. The matrix factor is a density relative to the Dirichlet prior.
Finite logarithmic moments restrict the family to finite free energy. -/
structure MeanField {m n k T : ℕ} (M : Model m n k T) where
  matrixDensity : Likelihood m n → ℝ
  policy : Fin (k + 1) → ℝ
  state : Fin (k + 1) → Fin (T + 1) → Fin (m + 1) → ℝ
  hMatrixMeasurable : Measurable matrixDensity
  hMatrixNonneg : ∀ A, 0 ≤ matrixDensity A
  hMatrixMass : ∫⁻ A, ENNReal.ofReal (matrixDensity A) ∂likelihoodPrior M = 1
  hPolicy : IsDist policy
  hState : ∀ π τ, IsDist (state π τ)
  hMatrixLog : Integrable (fun A => Real.log (matrixDensity A))
    ((likelihoodPrior M).withDensity fun A => ENNReal.ofReal (matrixDensity A))
  hLikelihoodLog : ∀ (τ : Fin M.t) s, Integrable (fun A => Real.log (A s (M.observations τ)))
    ((likelihoodPrior M).withDensity fun A => ENNReal.ofReal (matrixDensity A))

/-- The continuous approximate posterior `Q(A)`. -/
noncomputable def matrixPosterior {m n k T : ℕ} {M : Model m n k T} (q : MeanField M) :
    Measure (Likelihood m n) :=
  (likelihoodPrior M).withDensity fun A => ENNReal.ofReal (q.matrixDensity A)

/-- `Q(π) ∏τ Q(sτ | π)` on the finite latent space. -/
noncomputable def discretePosterior {m n k T : ℕ} {M : Model m n k T} (q : MeanField M)
    (z : DiscreteLatent m k T) : ℝ :=
  q.policy z.1 * ∏ τ, q.state z.1 τ (z.2 τ)

/-- The mixed discrete–continuous mean-field posterior `Q(A) Q(π) ∏τ Q(sτ | π)`. -/
noncomputable def meanFieldMeasure {m n k T : ℕ} {M : Model m n k T} (q : MeanField M) :
    Measure (Likelihood m n × DiscreteLatent m k T) :=
  (reference M).withDensity fun z =>
    ENNReal.ofReal (q.matrixDensity z.1 * discretePosterior q z.2)

/-- Variational free energy, using the existing finite ELBO for the discrete latent
variables and integrating the matrix contribution against its continuous posterior. -/
noncomputable def freeEnergy {m n k T : ℕ} {M : Model m n k T} (q : MeanField M) : ℝ :=
  ∫ A, Real.log (q.matrixDensity A) -
    Cslib.MachineLearning.Variational.elbo (jointDensity M A) (discretePosterior q)
      ∂matrixPosterior q

/-- The four terms of policy-conditioned free energy: state negative entropy,
observed likelihood, initial-state prior, and consecutive-state transitions. -/
noncomputable def policyFreeEnergy {m n k T : ℕ} {M : Model m n k T} (q : MeanField M)
    (π : Fin (k + 1)) : ℝ :=
  (∑ τ, ∑ s, q.state π τ s * Real.log (q.state π τ s)) -
  (∑ τ : Fin M.t, ∑ s, q.state π ⟨τ.val, lt_of_lt_of_le τ.isLt M.ht⟩ s *
    ∫ A, Real.log (A s (M.observations τ)) ∂matrixPosterior q) -
  (∑ s, q.state π 0 s * Real.log (M.initial s)) -
  ∑ τ : Fin T, ∑ s, ∑ s', q.state π τ.castSucc s * q.state π τ.succ s' *
    Real.log (M.transition τ π s s')

/-- **Variational free energy of a POMDP generative model.** For finite nonempty hidden-state,
outcome and policy sets, a positive horizon, categorical initial/policy/transition laws,
Dirichlet likelihood-column priors and a mean-field posterior, the expected log-density ratio
is the sum of the matrix KL, policy KL and expected policy-conditioned free energy.
It also equals KL to the exact posterior minus log evidence and upper-bounds surprisal.
Minimizing over the stated mean-field family is therefore equivalent to minimizing KL to
that posterior; this asserts neither existence of a minimizer nor convergence of an algorithm.

The matrix prior is used as the reference measure, so its density is one and its log cancels
in the ratio. The finite KL formula is the one identified with measure-theoretic divergence by
`InformationTheory.toReal_klDiv_eq_sum`. The four policy terms are `policyFreeEnergy`.
Positive initial, policy and transition probabilities and finite logarithmic moments are
explicit support/finiteness conditions for the real-valued identities. Zero posterior masses
are allowed. A positive horizon is written `T + 1`, with `T` transitions and `t ≤ T + 1`
observations; arbitrary finite nonempty alphabets are represented by `Fin (m + 1)`,
`Fin (n + 1)` and `Fin (k + 1)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Sections 4.2–4.3, Equations (5)–(6),
https://doi.org/10.1016/j.jmp.2020.102447. -/
theorem_wanted freeEnergy_decomposition {m n k T : ℕ} (M : Model m n k T) (q : MeanField M) :
  let J := observedJoint M
  let evidence := J.real Set.univ
  let posterior := (J Set.univ)⁻¹ • J
  let Q := meanFieldMeasure q
  let divergence := fun r : MeanField M => (klDiv (meanFieldMeasure r) posterior).toReal
  0 < evidence ∧ IsProbabilityMeasure posterior ∧ IsProbabilityMeasure Q ∧
  freeEnergy q =
    (∫ z, Real.log (q.matrixDensity z.1 * discretePosterior q z.2) -
      Real.log (jointDensity M z.1 z.2) ∂Q) ∧
  freeEnergy q = (klDiv (matrixPosterior q) (likelihoodPrior M)).toReal +
    Cslib.MachineLearning.Variational.kl q.policy M.policy +
    ∑ π, q.policy π * policyFreeEnergy q π ∧
  klDiv Q posterior ≠ ∞ ∧
  freeEnergy q = divergence q - Real.log evidence ∧
  -Real.log evidence ≤ freeEnergy q ∧
  ((∀ r : MeanField M, freeEnergy q ≤ freeEnergy r) ↔
    ∀ r : MeanField M, divergence q ≤ divergence r)

/-! ## Expected free energy -/

/-- **Predictive approximate posterior.** A predictive approximate posterior at a future time
`τ > t`, on the hidden states `Fin (m + 1)`, outcomes `Fin (n + 1)`, policies `Fin (k + 1)` and
likelihood matrices `Likelihood m n` of `Model`: policy probabilities `Q(π)` and, for each policy,
a probability measure `Q(s_τ, A | π)` on final hidden states and likelihood matrices, under which
the column `A s_τ` of the final state is almost surely a probability vector. Outcomes are predicted
by that column, `Q(o_τ | s_τ, A, π) = P(o_τ | s_τ, A) = A s_τ o_τ`, so policies and outcomes are
conditionally independent given `(s_τ, A)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1 and Appendix C, https://doi.org/10.1016/j.jmp.2020.102447. -/
structure PredictivePosterior (m n k : ℕ) where
  policy : Fin (k + 1) → ℝ
  stateMatrix : Fin (k + 1) → Measure (Fin (m + 1) × Likelihood m n)
  hPolicy : IsDist policy
  hStateMatrix : ∀ π, IsProbabilityMeasure (stateMatrix π)
  hColumn : ∀ π, ∀ᵐ x ∂stateMatrix π, IsDist (x.2 x.1)

namespace PredictivePosterior

variable {m n k : ℕ}

/-- **Predicted final states and matrices.** The marginal `Q(s_τ, A) = ∑_π Q(π) Q(s_τ, A | π)` of
a predictive approximate posterior on final hidden states and likelihood matrices.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Appendix C, https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def marginal (q : PredictivePosterior m n k) :
    Measure (Fin (m + 1) × Likelihood m n) :=
  ∑ π, ENNReal.ofReal (q.policy π) • q.stateMatrix π

/-- **Policy posterior given the final state and matrix.** `Q(π | s_τ, A)`, by Bayes' rule the
policy probability `Q(π)` times the Radon–Nikodym derivative of `Q(s_τ, A | π)` with respect to
the marginal `Q(s_τ, A)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Appendix C, Lemma 1, https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def policyGiven (q : PredictivePosterior m n k) (π : Fin (k + 1))
    (x : Fin (m + 1) × Likelihood m n) : ℝ :=
  q.policy π * ((q.stateMatrix π).rnDeriv q.marginal x).toReal

/-- **Risk of a policy.** The divergence `D_KL[Q(s_τ, A | π) ‖ P(s_τ, A)]` of the predicted final
states and matrices under policy `π` from the target distribution `P`, as a real number
(`toReal`, so an infinite divergence reads as `0`).

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1, Equation (10), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def risk (q : PredictivePosterior m n k)
    (P : Measure (Fin (m + 1) × Likelihood m n)) (π : Fin (k + 1)) : ℝ :=
  (klDiv (q.stateMatrix π) P).toReal

/-- **Expected log-likelihood of predicted outcomes.**
`E_{Q(s_τ, A | π) P(o_τ | s_τ, A)}[log P(o_τ | s_τ, A)]`, that is,
`∫ ∑_o A s_τ o log (A s_τ o) dQ(s_τ, A | π)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1, Equation (10), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def expectedLogLikelihood (q : PredictivePosterior m n k) (π : Fin (k + 1)) : ℝ :=
  ∫ x, ∑ o, x.2 x.1 o * Real.log (x.2 x.1 o) ∂q.stateMatrix π

/-- **Ambiguity of a policy.** The expected entropy `E_{Q(s_τ, A | π)} H[P(o_τ | s_τ, A)]` of
outcomes given the final state and matrix, `∫ ∑_o -A s_τ o log (A s_τ o) dQ(s_τ, A | π)`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 7, Equation (13), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def ambiguity (q : PredictivePosterior m n k) (π : Fin (k + 1)) : ℝ :=
  ∫ x, ∑ o, Real.negMulLog (x.2 x.1 o) ∂q.stateMatrix π

/-- **Expected free energy of a policy.** `G(π)`, the risk minus the expected log-likelihood of
predicted outcomes:
`G(π) = D_KL[Q(s_τ, A | π) ‖ P(s_τ, A)] - E_{Q(s_τ, A | π) P(o_τ | s_τ, A)}[log P(o_τ | s_τ, A)]`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1, Equation (10), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def expectedFreeEnergy (q : PredictivePosterior m n k)
    (P : Measure (Fin (m + 1) × Likelihood m n)) (π : Fin (k + 1)) : ℝ :=
  q.risk P π - q.expectedLogLikelihood π

/-- **Gibbs energy of a policy.** For a weight `β`,
`G(π; β) = D_KL[Q(s_τ, A | π) ‖ P(s_τ, A)] - E_{Q(o_τ, s_τ, A | π)}[β log P(o_τ | s_τ, A)]`.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Appendix C, Equation (C.2), https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def gibbsEnergy (q : PredictivePosterior m n k)
    (P : Measure (Fin (m + 1) × Likelihood m n)) (β : ℝ) (π : Fin (k + 1)) : ℝ :=
  q.risk P π - β * q.expectedLogLikelihood π

/-- **Relative precision of policies and outcomes.**
`β = E_Q[log Q(π | s_τ, A)] / E_Q[log P(o_τ | s_τ, A)]`, both expectations taken under the full
predictive approximate posterior `Q(o_τ, s_τ, A, π)`. When the denominator is `0`, `β` is `0`
(`x / 0 = 0`); the source leaves `β` undefined there.

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Appendix C, Lemma 1, https://doi.org/10.1016/j.jmp.2020.102447. -/
noncomputable def relativePrecision (q : PredictivePosterior m n k) : ℝ :=
  (∑ π, q.policy π * ∫ x, Real.log (q.policyGiven π x) ∂q.stateMatrix π) /
    ∑ π, q.policy π * q.expectedLogLikelihood π

/-- **Expected free energy as risk plus ambiguity.** Let `q` be a predictive approximate
posterior at a future time and `P` a target probability distribution on final hidden states and
likelihood matrices.

1. For every policy, the expected free energy `G(π)` is the risk plus the ambiguity, the expected
   entropy `E_{Q(s_τ, A | π)} H[P(o_τ | s_τ, A)]` of outcomes given the final state and matrix.
2. The relative precision `β = E_Q[log Q(π | s_τ, A)] / E_Q[log P(o_τ | s_τ, A)]` is nonnegative
   (it is `0` when the denominator is `0`, where the source leaves it undefined).
3. (Steady state.) If `E_Q[log P(o_τ | s_τ, A)] ≠ 0` and `D_KL[Q(s_τ, A) ‖ P(s_τ, A)]` is finite,
   then the expected surprisal of policies equals the expected Gibbs energy,
   `E_Q[-log Q(π)] = E_Q[G(π; β)]`, if and only if `Q(s_τ, A) = P(s_τ, A)`.
4. The Gibbs energy with `β = 1` is the expected free energy, and with `β = 0` it is the risk
   alone, `G(π; 0) = D_KL[Q(s_τ, A | π) ‖ P(s_τ, A)]` (KL control).

The source divides by `E_Q[log P(o_τ | s_τ, A)]` to define `β`, so the steady-state clause
assumes that it is nonzero. Divergences enter `G` as real numbers (`toReal`).

Source: L. Da Costa, T. Parr, N. Sajid, S. Veselic, V. Neacsu and K. Friston,
"Active inference on discrete state-spaces: a synthesis", Journal of Mathematical Psychology
99 (2020), 102447, Section 6.1, Equation (10), Section 7, Equation (13), and Appendix C,
Lemma 1, Equations (C.1)–(C.2) and Corollary 2, https://doi.org/10.1016/j.jmp.2020.102447. -/
theorem_wanted expectedFreeEnergy_risk_ambiguity (q : PredictivePosterior m n k)
    (P : Measure (Fin (m + 1) × Likelihood m n)) [IsProbabilityMeasure P] :
  (∀ π, q.expectedFreeEnergy P π = q.risk P π + q.ambiguity π) ∧
  0 ≤ q.relativePrecision ∧
  (∑ π, q.policy π * q.expectedLogLikelihood π ≠ 0 → klDiv q.marginal P ≠ ∞ →
    (∑ π, q.policy π * -Real.log (q.policy π) =
        ∑ π, q.policy π * q.gibbsEnergy P q.relativePrecision π ↔
      q.marginal = P)) ∧
  q.gibbsEnergy P 1 = q.expectedFreeEnergy P ∧
  q.gibbsEnergy P 0 = q.risk P

end PredictivePosterior

end WantedExt.Biology.POMDPFreeEnergyWanted
