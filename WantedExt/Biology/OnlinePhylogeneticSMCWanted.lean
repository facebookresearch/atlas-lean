/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.OnlinePhylogeneticSMC

/-!
# Consistency and limiting effective sample size of online phylogenetic SMC

The random object is the entire cloud. The convergence below is in probability, expressed by
its law at each particle budget; it does not require a coupling of different runs. Stage zero
is either the empty-tree start or the first ensemble supplied by stationary ergodic MCMC.
The unique-parent and reference-density requirements are explicit in `IsAttachmentStep`; no
limit of a particle approximation is postulated. The finite-integral ESS formula is distinct
from a uniform-in-generation lower bound for particular length- or likelihood-based proposals.
-/

@[expose] public section

open Domains.Biology.Phylogenetics.OnlineSMC MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace WantedExt.Biology.OnlinePhylogeneticSMC

variable {T : ℕ → Type*} [∀ j, MeasurableSpace (T j)]
    (μ : ∀ j, Measure (T j)) (u : ∀ j, T j → ℝ) (ρ : ∀ j, T (j + 1) → T j)
    (q : ∀ j, T j → T (j + 1) → ℝ) (P : ∀ j, Kernel (T j) (T j))
    (Q : ∀ j, Kernel (T j) (T (j + 1))) (K : ℕ → ℕ → ℕ)
    (initial : ∀ m, Measure (Fin (K 0 m) → T 0))

/-- **Consistency at a fixed generation.** At each stage through `n`, the target density is
measurable, nonnegative and integrable with positive evidence; every population is nonempty.
Each update has measurable pruning and nonnegative proposal factors positive exactly on the
parent fiber, a fiber-supported Markov proposal with the indicated averaged density, child
target coverage and a parent-posterior-invariant Markov move. Start with a singleton of
point-mass target or stationary ergodic paths of target marginal and growing length. All later
population sizes through `n` grow, at possibly different rates. For each posterior-integrable
test `φ` and `ε>0`, the probability that the normalized weighted estimate at `n` differs from
the posterior integral by more than `ε` tends to zero.

Sources: Dinh, Darling and Matsen, *Online Bayesian Phylogenetic Inference: Theoretical
Foundations via Sequential Monte Carlo*, doi:10.1093/sysbio/syx087; arXiv:1610.08148,
Criteria 3.1 and 3.7, Lemma 4.1 and Theorem 4.2 (test-function formulation). -/
public theorem_wanted particleMean_consistency (n : ℕ) (φ : T n → ℝ) (ε : ℝ) :
    (∀ j ≤ n, Measurable (u j) ∧ (∀ t, 0 ≤ u j t) ∧ Integrable (u j) (μ j) ∧
      0 < ∫ t, u j t ∂μ j) →
    (∀ j < n, IsAttachmentStep (μ j) (μ (j + 1)) (u j) (u (j + 1)) (ρ j) (q j) (P j) (Q j)) →
    IsSamplerStart (posterior (μ 0) (u 0)) (K 0) initial → (∀ j ≤ n, ∀ m, 0 < K j m) →
    (∀ j < n, Tendsto (K (j + 1)) atTop atTop) → Integrable φ (posterior (μ n) (u n)) →
    0 < ε → let w := generationWeight u ρ q
            Tendsto (fun m ↦ cloudLaw w P Q K initial m n
              {x | ε < |particleMean (w n) φ x - ∫ t, φ t ∂posterior (μ n) (u n)|})
              atTop (𝓝 0)

/-- **Asymptotic inverse ESS fraction.** Through generation `n+1` all target densities are
measurable, nonnegative, integrable and of positive mass, all populations are nonempty and
every post-initial population grows. Start with a point-mass singleton or a growing stationary
ergodic ensemble with target marginal. At each update assume measurable pruning, nonnegative
proposal factors positive exactly on the parent fiber, fiber-supported Markov attachment with
averaged density `p(parent(t)) q(parent(t),t)`, child target coverage, and a posterior-invariant
Markov move. If `p′²/(p∘ρ · q)` is integrable for the final child reference measure, then
`K/ESS` converges in probability to its integral: for every `ε>0` the probability of absolute
error greater than `ε` tends to zero. Here `p,p′` are normalized target densities. This is the
finite-second-moment case; an infinite integral is not represented by real division.

Sources: Dinh, Darling and Matsen, *Online Bayesian Phylogenetic Inference: Theoretical
Foundations via Sequential Monte Carlo*, doi:10.1093/sysbio/syx087; arXiv:1610.08148,
Theorem 6.1 and its proof using (8.2). -/
public theorem_wanted inverseEssFraction_tendsto (n : ℕ) (ε : ℝ) :
    (∀ j ≤ n + 1, Measurable (u j) ∧ (∀ t, 0 ≤ u j t) ∧ Integrable (u j) (μ j) ∧
      0 < ∫ t, u j t ∂μ j) →
    (∀ j ≤ n, IsAttachmentStep (μ j) (μ (j + 1)) (u j) (u (j + 1)) (ρ j) (q j) (P j) (Q j)) →
    IsSamplerStart (posterior (μ 0) (u 0)) (K 0) initial → (∀ j ≤ n + 1, ∀ m, 0 < K j m) →
    (∀ j ≤ n, Tendsto (K (j + 1)) atTop atTop) → 0 < ε →
    let χ := fun t ↦ (normalizedDensity (μ (n + 1)) (u (n + 1)) t) ^ 2 /
      (normalizedDensity (μ n) (u n) (ρ n t) * q n (ρ n t) t)
    let w := generationWeight u ρ q
    Integrable χ (μ (n + 1)) → Tendsto (fun m ↦ cloudLaw w P Q K initial m (n + 1)
      {x | ε < |(K (n + 1) m : ℝ) / effectiveSampleSize (fun i ↦ w (n + 1) (x i)) -
        ∫ t, χ t ∂μ (n + 1)|}) atTop (𝓝 0)

end WantedExt.Biology.OnlinePhylogeneticSMC
