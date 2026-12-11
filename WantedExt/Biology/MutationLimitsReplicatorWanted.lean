/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.MutationLimitsReplicator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Implicit-branch and spectral statements for multi-population mutation limits

The coordinate space of population `i` has `n i + 1` strategies, so deleting one frequency
removes exactly one redundant coordinate. Smoothness is required only on an open neighborhood
of the product of simplices. Stability concerns actual forward solutions on this product,
not just the eigenvalues of an ambient matrix.
-/

@[expose] public section

open Convexity Set Filter
open scoped Topology

namespace PopulationDynamics.ReplicatorMutator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)

private abbrev Ambient (n : ι → ℕ) := ∀ i, Fin (n i + 1) → ℝ

private abbrev MixedProfile (n : ι → ℕ) := ∀ i, StdSimplex ℝ (Fin (n i + 1))

private abbrev profileWeights {n : ι → ℕ} (x : MixedProfile n) : Ambient n :=
  fun i h => (x i).weights h

private abbrev profilePayoff {n : ι → ℕ} (F : Ambient n → Ambient n) (x : MixedProfile n) :=
  F (profileWeights x)

local notation "Δ" => MixedProfile n
local notation "w" => profileWeights (n := n)

variable (F : Ambient n → Ambient n) {U : Set (Ambient n)}

local notation "f" => profilePayoff F

/-- Let there be finitely many populations with finitely many nonempty strategy sets, and let
ambient payoffs be continuously differentiable on an open neighborhood of the simplex product.
There is a nonnegative threshold independent of the strictly positive reference profile. Above
that threshold the mutation equilibrium is unique and asymptotically stable, its weights depend
continuously differentiably on the rate, and the equilibrium tends to the reference at infinity.
The branch is constrained only above the threshold.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Lemmas 3.8–3.9 and
Proposition 3.10, DOI 10.1098/rspa.2019.0355. -/
theorem_wanted exists_stable_high_mutation_branch (hU : IsOpen U) (hΔ : ∀ x : Δ, w x ∈ U)
    (hF : ContDiffOn ℝ 1 F U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c : Δ, (∀ i h, 0 < w c i h) → ∃ b : ℝ → Δ,
      (∀ m > B, (∀ x : Δ, (∀ i h, field f c m x i h = 0) ↔ x = b m) ∧
        IsStableAttractor f c m (b m)) ∧
      ContDiffOn ℝ 1 (fun m => w (b m)) (Ioi B) ∧ Tendsto b atTop (𝓝 c)

/-- In finitely many finite nonempty populations, suppose payoffs are continuously
differentiable on an open neighborhood of the simplex product. If every pure payoff at a
profile is at most its population mean and the unmutated reduced Jacobian there is invertible,
then the singleton profile is a mutation limit for every strictly positive reference.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Definition 4.5 and
Lemma 4.6, DOI 10.1098/rspa.2019.0355. -/
theorem_wanted mutationLimit_singleton_of_regular (hU : IsOpen U) (hΔ : ∀ x : Δ, w x ∈ U)
    (hF : ContDiffOn ℝ 1 F U) (x : Δ) (hN : ∀ i h, f x i h ≤ meanPayoff f x i)
    (hJ : (reducedJacobian n F x).det ≠ 0) : IsMutationLimit f {x}

/-- In finitely many finite nonempty populations, suppose payoffs are continuously
differentiable on an open neighborhood of the simplex product, and each population's payoffs
are unchanged when only its own distribution changes. If every unilateral change to a distinct
distribution strictly decreases that population's average payoff at `x`, then `{x}` is an
attracting mutation limit.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Definitions 2.1 and
4.7 and Lemma 4.8, DOI 10.1098/rspa.2019.0355. -/
theorem_wanted attractingMutationLimit_singleton_of_strict_nash (hU : IsOpen U)
    (hΔ : ∀ x : Δ, w x ∈ U) (hF : ContDiffOn ℝ 1 F U)
    (hind : ∀ y : Δ, ∀ i (q : StdSimplex ℝ (Fin (n i + 1))) h,
      f (Function.update y i q) i h = f y i h)
    (x : Δ) (hs : ∀ i (q : StdSimplex ℝ (Fin (n i + 1))), q ≠ x i →
      meanPayoff f (Function.update x i q) i < meanPayoff f x i) : IsAttractingMutationLimit f {x}

/-- In finitely many finite nonempty populations with payoffs continuously differentiable on an
open neighborhood of the simplex product, every complex eigenvalue of the reduced unmutated
Jacobian at an attracting mutation limit point has nonpositive real part.

Sources: Bauer, Broom and Alonso, Proc. R. Soc. A 475 (2019), 20190355, Lemma 4.11,
DOI 10.1098/rspa.2019.0355. -/
theorem_wanted re_eigenvalue_nonpos_of_attractingMutationLimit (hU : IsOpen U)
    (hΔ : ∀ x : Δ, w x ∈ U) (hF : ContDiffOn ℝ 1 F U) (x : Δ)
    (hx : IsAttractingMutationLimit f {x}) (z : ℂ)
    (hz : ((reducedJacobian n F x).map Complex.ofReal).charpoly.IsRoot z) : z.re ≤ 0

end PopulationDynamics.ReplicatorMutator
