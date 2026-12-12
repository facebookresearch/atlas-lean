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

end WantedExt.Biology.POMDPFreeEnergyWanted
