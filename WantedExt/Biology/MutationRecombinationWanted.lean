/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.LaSalle
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Logic.Relation

@[expose] public section

namespace WantedExt.Biology.MutationRecombinationWanted

open Convexity Filter Topology
open scoped BigOperators

abbrev Genome (K : Type*) (n : ℕ) := Fin n → K

abbrev Similarity (K : Type*) (n : ℕ) :=
  (I : Finset (Fin n)) → (I → K) → (I → K) → ℝ

def substring {K : Type*} {n : ℕ} (I : Finset (Fin n)) (x : Genome K n) : I → K :=
  fun i => x i

def replace {K : Type*} {n : ℕ} (I : Finset (Fin n)) (x : Genome K n)
    (y : I → K) : Genome K n :=
  fun i => if h : i ∈ I then y ⟨i, h⟩ else x i

noncomputable def marginal {K : Type*} [Fintype K] {n : ℕ}
    (p : Genome K n → ℝ) (I : Finset (Fin n)) (y : I → K) : ℝ := by
  classical
  exact ∑ x, if substring I x = y then p x else 0

/-- The nonlinear mutation–recombination forward equation, including both flux directions. -/
noncomputable def rhs {K : Type*} [Fintype K] {n : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (p : Genome K n → ℝ) (x : Genome K n) : ℝ := by
  classical
  exact (∑ i, ∑ a, (α i a (x i) * p (Function.update x i a) - α i (x i) a * p x)) +
    κ * ∑ I : Finset (Fin n), ∑ y : I → K,
      (φ I y (substring I x) * marginal p I (substring I x) * p (replace I x y) -
        φ I (substring I x) y * marginal p I y * p x)

def IsSolution {K : Type*} [Fintype K] {n : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (μ : ℝ → StdSimplex ℝ (Genome K n)) : Prop :=
  ContinuousOn μ (Set.Ici 0) ∧ ∀ t > 0, ∀ x,
    HasDerivAt (fun s => (μ s).weights x) (rhs α κ φ (μ t).weights x) t

abbrev Population (K : Type*) (n N : ℕ) := Fin (N + 1) → Genome K n

/-- Empirical law of the $N + 1$ labelled individuals. -/
noncomputable def empirical {K : Type*} {n N : ℕ} (z : Population K n N)
    (x : Genome K n) : ℝ := by
  classical
  exact (∑ a, if z a = x then (1 : ℝ) else 0) / (N + 1)

/-- Each individual mutates at the site rates. For each subset it meets a uniformly chosen
donor, including itself, and copies the donor substring at rate $\kappa\,\varphi$. -/
noncomputable def generator {K : Type*} [Fintype K] {n N : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (f : Population K n N → ℝ) (z : Population K n N) : ℝ := by
  classical
  exact (∑ a, ∑ i, ∑ b, α i (z a i) b *
      (f (Function.update z a (Function.update (z a) i b)) - f z)) +
    κ / (N + 1) * ∑ a, ∑ b, ∑ I : Finset (Fin n),
      φ I (substring I (z a)) (substring I (z b)) *
        (f (Function.update z a (replace I (z a) (substring I (z b)))) - f z)

/-- Invariance under the concrete finite-state continuous-time generator. -/
def IsStationary {K : Type*} [Fintype K] {n N : ℕ}
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (ρ : StdSimplex ℝ (Population K n N)) : Prop :=
  ∀ f : Population K n N → ℝ, ∑ z, ρ.weights z * generator α κ φ f z = 0

noncomputable def deviationProbability {K : Type*} [Fintype K] {n N : ℕ}
    (ρ : StdSimplex ℝ (Population K n N)) (q : StdSimplex ℝ (Genome K n))
    (ε : ℝ) : ℝ := by
  classical
  exact ∑ z, if ε ≤ ‖fun x => empirical z x - q.weights x‖ then ρ.weights z else 0

/-- For a law $\rho$ on populations of $N + 1$ labelled individuals and genomes $x_1, \dots, x_m$,
the average under $\rho$ of the product over $j$ of the empirical frequency of $x_j$: the
probability that $m$ individuals drawn independently and uniformly, with replacement, from a
population distributed according to $\rho$ carry the genomes $x_1, \dots, x_m$, in this order. -/
noncomputable def sampleProbability {K : Type*} [Fintype K] {n N m : ℕ}
    (ρ : StdSimplex ℝ (Population K n N)) (x : Fin m → Genome K n) : ℝ :=
  ∑ z, ρ.weights z * ∏ j, empirical z (x j)

/-- **No stable subspecies from mutation and symmetric similarity-dependent recombination.**
For a finite nonempty alphabet and finitely many sites, nonnegative mutation rates with each
site chain irreducible, and any nonnegative recombination intensity and symmetric nonnegative
substring similarity, the forward equation has exactly one equilibrium. It is the product of
the single-site mutation stationary laws, and every initial law has a trajectory and every
trajectory converges to it. Stationary empirical frequencies for the individual process
`generator` converge in probability to this equilibrium as population size tends to infinity.
Every fixed number of genomes sampled uniformly with replacement has limiting joint law equal
to the product of the equilibrium laws. The indexing `N + 1` excludes empty populations.

Irreducibility means reachability by positive-rate directed mutation paths; mutation need not
be reversible. No monotonicity of similarity is assumed beyond nonnegativity and symmetry.
The biological conclusion concerns this mutation–recombination mechanism; drift, selection,
and asymmetric mechanisms can yield clustering. `Flow.lasalle` is the supplied invariance
principle for the entropy argument, not an additional assumption on the model.

S. A. Pirogov, A. N. Rybko, A. S. Kalinina and M. S. Gelfand,
"Recombination processes and non-linear Markov chains", Journal of Computational Biology 23
(2016), 711–717, https://doi.org/10.1089/cmb.2016.0051;
arXiv:1312.7653, Section 2, https://doi.org/10.48550/arXiv.1312.7653. -/
public theorem_wanted mutation_recombination_global_convergence
    (K : Type*) [Fintype K] [Nonempty K] (n : ℕ)
    (α : Fin n → K → K → ℝ) (κ : ℝ) (φ : Similarity K n)
    (hα : ∀ i a b, 0 ≤ α i a b)
    (hirr : ∀ i a b, Relation.ReflTransGen (fun a b => 0 < α i a b) a b)
    (hκ : 0 ≤ κ) (hφ : ∀ I u v, 0 ≤ φ I u v)
    (hsymm : ∀ I u v, φ I u v = φ I v u) :
    ∃ q : StdSimplex ℝ (Genome K n),
      (∀ p : StdSimplex ℝ (Genome K n), (∀ x, rhs α κ φ p.weights x = 0) ↔ p = q) ∧
      (∃ qSite : Fin n → StdSimplex ℝ K,
        (∀ i b, ∑ a, (α i a b * (qSite i).weights a - α i b a * (qSite i).weights b) = 0) ∧
        ∀ x, q.weights x = ∏ i, (qSite i).weights (x i)) ∧
      (∀ p : StdSimplex ℝ (Genome K n),
        ∃ μ : ℝ → StdSimplex ℝ (Genome K n), μ 0 = p ∧ IsSolution α κ φ μ) ∧
      (∀ μ : ℝ → StdSimplex ℝ (Genome K n),
        IsSolution α κ φ μ → Tendsto μ atTop (𝓝 q)) ∧
      (∀ N : ℕ, ∃ ρ : StdSimplex ℝ (Population K n N), IsStationary α κ φ ρ) ∧
      (∀ ρ : (N : ℕ) → StdSimplex ℝ (Population K n N),
        (∀ N, IsStationary α κ φ (ρ N)) →
        (∀ ε > 0, Tendsto (fun N => deviationProbability (ρ N) q ε) atTop (𝓝 0)) ∧
        ∀ (m : ℕ) (x : Fin m → Genome K n),
          Tendsto (fun N => sampleProbability (ρ N) x) atTop (𝓝 (∏ j, q.weights (x j))))

end WantedExt.Biology.MutationRecombinationWanted
