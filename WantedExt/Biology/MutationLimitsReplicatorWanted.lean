/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.MutationLimitsReplicator
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Implicit branches and spectral stability of mutation equilibria

Delete one frequency per population before computing the Jacobian. Smoothness is local to an
open neighborhood of the simplex product. The stability conclusions concern forward orbits of
the nonlinear field on that product, not just the eigenvalues of an ambient matrix.
-/

@[expose] public section

open Convexity Set Filter PopulationDynamics.ReplicatorMutator
open scoped Topology

namespace WantedExt.Biology.MutationLimitsReplicator

/-- Let there be finitely many populations with finite nonempty strategy sets, and let
ambient payoffs be continuously differentiable on an open neighborhood of the simplex product.
There is a nonnegative threshold independent of the strictly positive reference profile. Above
that threshold the mutation equilibrium is unique and asymptotically stable, its weights depend
continuously differentiably on the rate, and the equilibrium tends to the reference at infinity.
The branch is constrained only above the threshold.

Sources: Eventual form of Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355,
Lemmas 3.8–3.9 and Proposition 3.10, DOI 10.1098/rspa.2019.0355. Proposition 3.10 establishes
uniqueness above the spectral bound from Lemma 3.8 (see Remark 3.11); the statement here only
asserts the existence of a threshold. -/
theorem_wanted exists_stable_high_mutation_branch {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (F : (∀ i, S i → ℝ) → ∀ i, S i → ℝ) {U : Set (∀ i, S i → ℝ)} (hU : IsOpen U)
    (hΔ : ∀ x : ∀ i, StdSimplex ℝ (S i), (fun i h => (x i).weights h) ∈ U)
    (hF : ContDiffOn ℝ 1 F U) :
    let f := fun (x : ∀ i, StdSimplex ℝ (S i)) => F fun i h => (x i).weights h
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : ∀ i, StdSimplex ℝ (S i), (∀ i h, 0 < (c i).weights h) →
      ∃ b : ℝ → ∀ i, StdSimplex ℝ (S i),
        (∀ m > B, (∀ x, (∀ i h, field f c m x i h = 0) ↔ x = b m) ∧
          IsStableAttractor f c m (b m)) ∧
        ContDiffOn ℝ 1 (fun m i h => (b m i).weights h) (Ioi B) ∧ Tendsto b atTop (𝓝 c)

/-- In finitely many finite nonempty populations, suppose payoffs are continuously
differentiable on an open neighborhood of the simplex product and each population's pure payoffs
are unchanged by changes to its own distribution alone. If every pure payoff at a profile is at
most its population mean and the unmutated reduced Jacobian there is invertible, then the
singleton profile is a mutation limit for every strictly positive reference.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Definitions 2.1 and 4.5
and Lemma 4.6, DOI 10.1098/rspa.2019.0355. -/
theorem_wanted mutationLimit_singleton_of_regular {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (F : (∀ i, Fin (n i + 1) → ℝ) → ∀ i, Fin (n i + 1) → ℝ)
    {U : Set (∀ i, Fin (n i + 1) → ℝ)} (hU : IsOpen U)
    (hΔ : ∀ x : ∀ i, StdSimplex ℝ (Fin (n i + 1)), (fun i h => (x i).weights h) ∈ U)
    (hF : ContDiffOn ℝ 1 F U) (x : ∀ i, StdSimplex ℝ (Fin (n i + 1))) :
    let f := fun (y : ∀ i, StdSimplex ℝ (Fin (n i + 1))) => F fun i h => (y i).weights h
    (∀ y i (q : StdSimplex ℝ (Fin (n i + 1))) h, f (Function.update y i q) i h = f y i h) →
    (∀ i h, f x i h ≤ meanPayoff f x i) → (reducedJacobian n F x).det ≠ 0 → IsMutationLimit f {x}

/-- In finitely many finite nonempty populations, suppose payoffs are continuously
differentiable on an open neighborhood of the simplex product, and each population's payoffs
are unchanged when only its own distribution changes. If every unilateral change to a distinct
distribution strictly decreases that population's average payoff at `x`, then `{x}` is an
attracting mutation limit.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Definitions 2.1 and
4.7 and Lemma 4.8, DOI 10.1098/rspa.2019.0355. -/
theorem_wanted attractingMutationLimit_singleton_of_strict_nash {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    (F : (∀ i, S i → ℝ) → ∀ i, S i → ℝ) {U : Set (∀ i, S i → ℝ)} (hU : IsOpen U)
    (hΔ : ∀ x : ∀ i, StdSimplex ℝ (S i), (fun i h => (x i).weights h) ∈ U)
    (hF : ContDiffOn ℝ 1 F U) (x : ∀ i, StdSimplex ℝ (S i)) :
    let f := fun (y : ∀ i, StdSimplex ℝ (S i)) => F fun i h => (y i).weights h
    (∀ y i (q : StdSimplex ℝ (S i)) h, f (Function.update y i q) i h = f y i h) →
    (∀ i (q : StdSimplex ℝ (S i)), q ≠ x i → meanPayoff f (Function.update x i q) i <
      meanPayoff f x i) → IsAttractingMutationLimit f {x}

/-- In finitely many finite nonempty populations with payoffs continuously differentiable on an
open neighborhood of the simplex product, every complex eigenvalue of the reduced unmutated
Jacobian at an attracting mutation limit point has nonpositive real part.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Lemma 4.11,
DOI 10.1098/rspa.2019.0355. -/
theorem_wanted re_eigenvalue_nonpos_of_attractingMutationLimit {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (F : (∀ i, Fin (n i + 1) → ℝ) → ∀ i, Fin (n i + 1) → ℝ)
    {U : Set (∀ i, Fin (n i + 1) → ℝ)} (hU : IsOpen U)
    (hΔ : ∀ x : ∀ i, StdSimplex ℝ (Fin (n i + 1)), (fun i h => (x i).weights h) ∈ U)
    (hF : ContDiffOn ℝ 1 F U) (x : ∀ i, StdSimplex ℝ (Fin (n i + 1))) :
    let f := fun (y : ∀ i, StdSimplex ℝ (Fin (n i + 1))) => F fun i h => (y i).weights h
    IsAttractingMutationLimit f {x} →
      ∀ z : ℂ, ((reducedJacobian n F x).map Complex.ofReal).charpoly.IsRoot z → z.re ≤ 0

end WantedExt.Biology.MutationLimitsReplicator
