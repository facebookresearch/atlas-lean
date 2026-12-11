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
# Almost-sure limits for coupled online phylogenetic particle clouds

For each budget the joint cloud law is that of multinomial selection, a move and attachment.
An almost-sure statement also needs a joint construction *across* budgets. Fix the real readout
first. For every budget use the same pair of independent uniforms: the first selects its readout
quantile, the second selects a whole cloud conditionally at that level. `map_coupledCloud` shows
that this preserves the within-budget law. This is a readout-specific construction; it makes
no claim about independent reruns or about a single exceptional set for every integrable test.

The published Theorems 10 and 13 give the limits; the coupling and dominated-start formulation
here are explicit choices, not a construction specified in the paper. These are supporting
statements on measured parent and child spaces, not a construction of the space of bounded-edge
trees or the uniform-in-generation estimates for particular attachment proposals.
-/

@[expose] public section

open Domains.Biology.Phylogenetics.OnlineSMC MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace WantedExt.Biology.OnlinePhylogeneticSMC

variable {T : ℕ → Type*} [∀ j, MeasurableSpace (T j)] [∀ j, StandardBorelSpace (T j)]
    [∀ j, Nonempty (T j)] (μ : ∀ j, Measure (T j)) (u : ∀ j, T j → ℝ)
    (ρ : ∀ j, T (j + 1) → T j) (q : ∀ j, T j → T (j + 1) → ℝ)
    (P : ∀ j, Kernel (T j) (T j)) (Q : ∀ j, Kernel (T j) (T (j + 1)))
    (K : ℕ → ℕ → ℕ) (initial : ∀ m, Measure (Fin (K 0 m) → T 0))

/-- **Almost-sure consistency of a fixed test at generation `n`.** On nonempty standard Borel
state spaces, each raw target through `n` is measurable, nonnegative and integrable with
positive evidence. Each step has measurable pruning and nonnegative proposal factors positive
exactly on the parent fiber, a fiber-supported Markov attachment with the indicated averaged
density, child target coverage, and a parent-posterior-invariant Markov move. The seed is a
point-mass singleton or growing prefixes from a probability path law dominated after fixed
burn-in by a stationary shift-ergodic target path law. All populations are nonempty and all
post-initial counts through `n` grow at possibly different rates. For a fixed measurable,
posterior-integrable `φ`, the budget-indexed clouds have probability laws, and the weighted
means on their common-quantile whole-cloud coupling tend almost surely to the posterior mean.

Sources: Dinh, Darling and Matsen, *Online Bayesian Phylogenetic Inference: Theoretical
Foundations via Sequential Monte Carlo*, doi:10.1093/sysbio/syx087, Theorem 10;
arXiv:1610.08148, Theorem 4.2. The readout-specific coupling is specified here. -/
public theorem_wanted particleMean_consistency (n : ℕ) (φ : T n → ℝ) :
    (∀ j ≤ n, Measurable (u j) ∧ (∀ t, 0 ≤ u j t) ∧ Integrable (u j) (μ j) ∧
      0 < ∫ t, u j t ∂μ j) →
    (∀ j < n, IsAttachmentStep (μ j) (μ (j + 1)) (u j) (u (j + 1)) (ρ j) (q j) (P j) (Q j)) →
    IsSamplerStart (posterior (μ 0) (u 0)) (K 0) initial → (∀ j ≤ n, ∀ m, 0 < K j m) →
    (∀ j < n, Tendsto (K (j + 1)) atTop atTop) → Measurable φ →
    Integrable φ (posterior (μ n) (u n)) →
    let w := generationWeight u ρ q
    let L := fun m ↦ cloudLaw w P Q K initial m n
    let s := fun m (x : Fin (K n m) → T n) ↦ particleMean (w n) φ x
    ∃ hL : ∀ m, IsProbabilityMeasure (L m), ∀ᵐ ω ∂(volume : Measure (unitInterval × unitInterval)),
      Tendsto (fun m ↦ s m (coupledCloud (L m) (hL m) (s m) ω)) atTop
        (𝓝 (∫ t, φ t ∂posterior (μ n) (u n)))

/-- **Almost-sure limit of the inverse ESS fraction.** Through `n+1` the nonempty standard
Borel spaces have measurable nonnegative integrable raw target densities of positive mass.
All populations are nonempty, and every post-initial population grows. Start with a singleton
of point-mass target or growing prefixes from a probability path law dominated after fixed
burn-in by a stationary shift-ergodic target path law. Each update has measurable pruning,
nonnegative proposal factors positive exactly on the parent fiber, fiber-supported Markov
attachment with density `p(parent(t)) q(parent(t),t)` after averaging, child target coverage,
and a posterior-invariant Markov move. If `χ=p′²/(p∘ρ · q)` is integrable against the child
reference measure, the budget-indexed cloud laws are probabilities, and `K/ESS` on their
common-quantile whole-cloud coupling tends almost surely to `∫χ`. Here `p,p′` are normalized
densities; this finite-integral statement does not assign a real number to an infinite moment.

Sources: Dinh, Darling and Matsen, *Online Bayesian Phylogenetic Inference: Theoretical
Foundations via Sequential Monte Carlo*, doi:10.1093/sysbio/syx087, Theorem 13;
arXiv:1610.08148, Theorem 6.1. The readout-specific coupling is specified here. -/
public theorem_wanted inverseEssFraction_tendsto (n : ℕ) :
    (∀ j ≤ n + 1, Measurable (u j) ∧ (∀ t, 0 ≤ u j t) ∧ Integrable (u j) (μ j) ∧
      0 < ∫ t, u j t ∂μ j) →
    (∀ j ≤ n, IsAttachmentStep (μ j) (μ (j + 1)) (u j) (u (j + 1)) (ρ j) (q j) (P j) (Q j)) →
    IsSamplerStart (posterior (μ 0) (u 0)) (K 0) initial → (∀ j ≤ n + 1, ∀ m, 0 < K j m) →
    (∀ j ≤ n, Tendsto (K (j + 1)) atTop atTop) →
    let χ := fun t ↦ (normalizedDensity (μ (n + 1)) (u (n + 1)) t) ^ 2 /
      (normalizedDensity (μ n) (u n) (ρ n t) * q n (ρ n t) t)
    let w := generationWeight u ρ q
    let L := fun m ↦ cloudLaw w P Q K initial m (n + 1)
    let s := fun m (x : Fin (K (n + 1) m) → T (n + 1)) ↦
      (K (n + 1) m : ℝ) / effectiveSampleSize (fun i ↦ w (n + 1) (x i))
    Integrable χ (μ (n + 1)) → ∃ hL : ∀ m, IsProbabilityMeasure (L m),
      ∀ᵐ ω ∂(volume : Measure (unitInterval × unitInterval)),
        Tendsto (fun m ↦ s m (coupledCloud (L m) (hL m) (s m) ω)) atTop (𝓝 (∫ t, χ t ∂μ (n + 1)))

end WantedExt.Biology.OnlinePhylogeneticSMC
