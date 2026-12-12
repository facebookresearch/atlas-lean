/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNErgodicity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Marginal laws of hierarchic first-order reaction networks

This file states a characteristic solution and the marginal-distribution classification for a
hierarchic first-order stochastic reaction network. The species are split into an independent level
and a dependent level. A reaction in the independent level consumes at most one independent
molecule, produces at most one independent molecule, and may produce any number of dependent
molecules. Reactions in the dependent level are monomolecular.

The chemical master equation uses the shared stochastic mass-action propensity and firing
conventions. Its solution is recorded through the method-of-characteristics identity for the joint
probability generating function; the matrix-exponential and Magnus-series formulas used to solve the
hierarchic characteristic system are not encoded here. Product-Poisson initial data means a product
law with strictly positive means for the independent species and nonnegative means for dependent
species. The positivity is needed because the source's discrete compound Poisson parameter is
strictly positive. For the analogous `KTB∞` conclusion under deterministic initialization,
every independent species is required to start with at least one molecule. Proposition 6 of the
source omits a needed initial-state restriction: the zero-catalyst example shows that some such
restriction is necessary, while this uniform positivity condition suffices.

Source: Matthias Reis, Justus A. Kromer and Edda Klipp, "General solution of the chemical master
equation and modality of marginal distributions for hierarchic first-order reaction networks",
Journal of Mathematical Biology 77 (2018), 377–419, Sections 2–4, Definitions 2–8,
Propositions 1–3, 6–7, Theorems 1–3 and Example 5, https://doi.org/10.1007/s00285-018-1205-2.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WantedExt.Biology.SystemsBiology.HierarchicFirstOrderMarginalsWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.StochasticCRNErgodicity
open MathlibExt.Biology.Dynamics.SystemsBiology

variable {ι κ ρ : Type*}

/-- The molecule-count state of independent species `ι` and dependent species `κ`. -/
abbrev State (ι κ : Type*) := Sum ι κ → ℕ

/-- A stochastic reaction network together with its mass-action rate constants.

Source: Reis–Kromer–Klipp (2018), equations (12)–(13). -/
structure Params (ι κ ρ : Type*) where
  /-- The source and product complexes. -/
  network : ReactionNetwork (Sum ι κ) ρ
  /-- The reaction-rate constants. -/
  rate : ρ → ℝ

/-- A nonnegative mass function of total mass one. -/
def IsProbabilityMass {α : Type*} (q : α → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ HasSum q 1

/-- The ordinary probability generating function of a mass function on `ℕ`.

Source: Reis–Kromer–Klipp (2018), equation (3), in one variable. -/
noncomputable def massPGF (q : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' n, q n * s ^ n

/-- A Poisson law, expressed by its PGF `exp (λ (s - 1))`, including `λ = 0`.

Source: Reis–Kromer–Klipp (2018), Theorem 2. -/
def IsPoissonMass (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ lam : ℝ, 0 ≤ lam ∧
    ∀ s ∈ Icc (0 : ℝ) 1, massPGF q s = Real.exp (lam * (s - 1))

/-- A convolution of finitely many binomial laws, with separately varying success probabilities,
and a Poisson law. Its PGF is
`(∏ j, (1 - θ j + θ j * s) ^ trials j) * exp (λ * (s - 1))`.

Source: Reis–Kromer–Klipp (2018), equation (23) and Theorem 2. -/
def IsBinomialProductPoissonConvolution (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧
    ∃ m : ℕ, ∃ trials : Fin m → ℕ, ∃ theta : Fin m → ℝ, ∃ lam : ℝ,
      (∀ j, theta j ∈ Icc (0 : ℝ) 1) ∧ 0 ≤ lam ∧
        ∀ s ∈ Icc (0 : ℝ) 1,
          massPGF q s = (∏ j, (1 - theta j + theta j * s) ^ trials j) *
            Real.exp (lam * (s - 1))

/-- A discrete compound Poisson law whose compounding PGF has infinite degree.

Source: Reis–Kromer–Klipp (2018), Definition 5 and equation (24). -/
def IsDCPInfinite (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ lam : ℝ, ∃ alpha : ℕ → ℝ,
    0 < lam ∧ IsProbabilityMass alpha ∧ alpha 0 = 0 ∧
      (∀ N, ∃ i, N < i ∧ alpha i ≠ 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        massPGF q s = Real.exp (lam * (massPGF alpha s - 1))

/-- A Khatri Type B law whose generalizing PGF has infinite degree. The source permits the
number of trials to be `1`, so every probability law of infinite support belongs to this class; it
also permits zero trials, which puts `δ₀` in the class.

Source: Reis–Kromer–Klipp (2018), Definition 6 and equation (25). -/
def IsKTBInfinite (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ trials : ℕ, ∃ alpha : ℕ → ℝ,
    IsProbabilityMass alpha ∧ (∀ N, ∃ i, N < i ∧ alpha i ≠ 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, massPGF q s = (massPGF alpha s) ^ trials

/-- A coefficient sequence has exact finite degree `N`.

Source: Reis–Kromer–Klipp (2018), equations (24)–(25). -/
def HasExactDegree (alpha : ℕ → ℝ) (N : ℕ) : Prop :=
  alpha N ≠ 0 ∧ ∀ i, N < i → alpha i = 0

/-- A discrete compound Poisson law of exact finite degree `N`.

Source: Reis–Kromer–Klipp (2018), Definition 5 and equation (24). -/
def IsDCPOfDegree (N : ℕ) (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ lam : ℝ, ∃ alpha : ℕ → ℝ,
    0 < lam ∧ IsProbabilityMass alpha ∧ alpha 0 = 0 ∧ HasExactDegree alpha N ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        massPGF q s = Real.exp (lam * (massPGF alpha s - 1))

/-- A Khatri Type B law of exact finite degree `N`. Because the source permits one trial, this class
contains every law supported on `{0, …, N}` with nonzero mass at `N`.

Source: Reis–Kromer–Klipp (2018), Definition 6 and equation (25). -/
def IsKTBOfDegree (N : ℕ) (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ trials : ℕ, ∃ alpha : ℕ → ℝ,
    IsProbabilityMass alpha ∧ HasExactDegree alpha N ∧
      ∀ s ∈ Icc (0 : ℝ) 1, massPGF q s = (massPGF alpha s) ^ trials

/-- A probability mass function is unimodal if it weakly increases up to some mode and weakly
decreases afterwards.

Source: Reis–Kromer–Klipp (2018), Definition 7. -/
def IsUnimodalMass (q : ℕ → ℝ) : Prop :=
  ∃ mode : ℕ, (∀ n, n < mode → q n ≤ q (n + 1)) ∧
    ∀ n, mode ≤ n → q (n + 1) ≤ q n

/-- The `DCP∞` class is conditionally multimodal: it contains a non-unimodal member.

Source: Reis–Kromer–Klipp (2018), Definition 8 and Proposition 7. -/
def DCPInfiniteConditionallyMultimodal : Prop :=
  ∃ q : ℕ → ℝ, IsDCPInfinite q ∧ ¬ IsUnimodalMass q

/-- The `KTB∞` class is conditionally multimodal: it contains a non-unimodal member.

Source: Reis–Kromer–Klipp (2018), Definition 8 and Proposition 7. -/
def KTBInfiniteConditionallyMultimodal : Prop :=
  ∃ q : ℕ → ℝ, IsKTBInfinite q ∧ ¬ IsUnimodalMass q

/-- The exact-degree `DCP` class is conditionally multimodal.

Source: Reis–Kromer–Klipp (2018), Definition 8 and Proposition 7. -/
def DCPDegreeConditionallyMultimodal (N : ℕ) : Prop :=
  ∃ q : ℕ → ℝ, IsDCPOfDegree N q ∧ ¬ IsUnimodalMass q

/-- The exact-degree `KTB` class is conditionally multimodal.

Source: Reis–Kromer–Klipp (2018), Definition 8 and Proposition 7. -/
def KTBDegreeConditionallyMultimodal (N : ℕ) : Prop :=
  ∃ q : ℕ → ℝ, IsKTBOfDegree N q ∧ ¬ IsUnimodalMass q

/-- The terminal dependent generating vector for the marginal of `X`: `s_X = s` and all other
dependent variables equal one.

Source: Reis–Kromer–Klipp (2018), Propositions 3 and 6. -/
def marginalTerminal [DecidableEq κ] (X : κ) (s : ℝ) : κ → ℝ :=
  fun d => if d = X then s else 1

namespace Params

/-- A reaction belongs to system I: it consumes only independent species, has order at most one,
produces at most one independent molecule, and may produce any number of dependent molecules.

Source: Reis–Kromer–Klipp (2018), equation (12). -/
def IsSystemI [Fintype ι] (P : Params ι κ ρ) (r : ρ) : Prop :=
  (∀ d, P.network.src r (Sum.inr d) = 0) ∧
    (∑ i, P.network.src r (Sum.inl i)) ≤ 1 ∧
    (∑ i, P.network.prod r (Sum.inl i)) ≤ 1

/-- A reaction belongs to system II: it involves only dependent species and is monomolecular,
including production from or degradation to the empty complex.

Source: Reis–Kromer–Klipp (2018), equation (13). -/
def IsSystemII [Fintype κ] (P : Params ι κ ρ) (r : ρ) : Prop :=
  (∀ i, P.network.src r (Sum.inl i) = 0) ∧
    (∀ i, P.network.prod r (Sum.inl i) = 0) ∧
    (∑ d, P.network.src r (Sum.inr d)) ≤ 1 ∧
    (∑ d, P.network.prod r (Sum.inr d)) ≤ 1

/-- The source's two-level hierarchic first-order network assumptions.

Source: Reis–Kromer–Klipp (2018), Definition 3 and equations (12)–(13). -/
def IsHierarchic [Fintype ι] [Fintype κ] (P : Params ι κ ρ) : Prop :=
  (∀ r, 0 < P.rate r) ∧ ∀ r, P.IsSystemI r ∨ P.IsSystemII r

/-- The time-dependent chemical master equation for the shared stochastic mass-action propensity.
At each state, the derivative is incoming probability flux minus outgoing probability flux.

Source: Reis–Kromer–Klipp (2018), equation (1). -/
def IsCMESolution [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → IsProbabilityMass (p t)) ∧
    ∀ t, 0 ≤ t → ∀ x,
      HasDerivAt (fun u => p u x)
        ((∑ r ∈ univ.filter (fun r => P.network.prod r ≤ x),
            p t (P.network.unfire r x) *
              P.network.propensity P.rate r (P.network.unfire r x)) -
          p t x * ∑ r, P.network.propensity P.rate r x) t

/-- The joint probability generating function of a mass function on molecule-count states.

Source: Reis–Kromer–Klipp (2018), equation (3). -/
noncomputable def jointPGF [Fintype ι] [Fintype κ]
    (q : State ι κ → ℝ) (s : Sum ι κ → ℝ) : ℝ :=
  ∑' x, q x * ∏ a, s a ^ x a

/-- The characteristic vector field associated with the first-order master-equation PDE.

Source: Reis–Kromer–Klipp (2018), equation (6). -/
noncomputable def characteristicField [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (s : Sum ι κ → ℝ) : Sum ι κ → ℝ :=
  fun a => -∑ r, P.rate r * P.network.src r a *
    ((∏ b, s b ^ P.network.prod r b) - s a)

/-- The scalar term in the characteristic equation for the PGF, contributed by source-free
reactions. The indicator here tests whether the whole source complex is empty, replacing the
printed factor `∑ j, (1 - Q_ji)` in equation (7), which does not select exactly source-free
reactions.

Source: Reis–Kromer–Klipp (2018), equation (7). -/
noncomputable def characteristicGrowth [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (s : Sum ι κ → ℝ) : ℝ :=
  ∑ r, P.rate r * (if ∑ a, P.network.src r a = 0 then 1 else 0) *
    ((∏ a, s a ^ P.network.prod r a) - 1)

/-- A solution has the source's characteristic representation when its joint PGF at `(s,t)` is its
initial PGF at the foot of a characteristic, multiplied by the integrated source-free factor.

Source: Reis–Kromer–Klipp (2018), equations (6)–(7). -/
def HasCharacteristicRepresentation [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ s : Sum ι κ → ℝ, (∀ a, s a ∈ Icc (0 : ℝ) 1) →
    ∃ c : ℝ → Sum ι κ → ℝ,
    c t = s ∧
      (∀ u ∈ Icc 0 t, HasDerivAt c (P.characteristicField (c u)) u) ∧
      jointPGF (p t) s = jointPGF (p 0) (c 0) *
        Real.exp (∫ u in (0 : ℝ)..t, P.characteristicGrowth (c u))

/-- A probability-valued master-equation solution satisfying the method-of-characteristics identity.
This predicate does not encode the hierarchy's affine matrix-exponential or Magnus-series solution.

Source: Reis–Kromer–Klipp (2018), equations (6)–(7). -/
def IsCharacteristicCMESolution [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  P.IsCMESolution p ∧ P.HasCharacteristicRepresentation p

/-- The autonomous characteristic vector field of the dependent, monomolecular subsystem.

Source: Reis–Kromer–Klipp (2018), equation (16). -/
noncomputable def dependentCharacteristicField [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (s : κ → ℝ) : κ → ℝ :=
  fun d => P.characteristicField (Sum.elim (fun _ => 1) s) (Sum.inr d)

/-- A dependent characteristic ending at `terminal` at time `t`.

Source: Reis–Kromer–Klipp (2018), equations (16) and (22). -/
def IsDependentCharacteristicTo [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (terminal : κ → ℝ) (t : ℝ) (c : ℝ → κ → ℝ) : Prop :=
  c t = terminal ∧
    ∀ u ∈ Icc 0 t, HasDerivAt c (P.dependentCharacteristicField (c u)) u

/-- The dependent-variable factor in the independent characteristic coefficient matrix, evaluated
along a dependent characteristic.

Source: Reis–Kromer–Klipp (2018), equation (22). -/
noncomputable def dependentFactor [Fintype κ] (P : Params ι κ ρ) (r : ρ)
    (s : κ → ℝ) : ℝ :=
  ∏ d, s d ^ P.network.prod r (Sum.inr d)

/-- The coefficient matrix `J(s_dep)` of the independent part of the characteristic system. The
Kronecker delta in this definition corrects the constant `1` printed inside every entry in equation
(20); differentiating equation (14) gives `δ_pq`.

Source: Reis–Kromer–Klipp (2018), equation (20). -/
noncomputable def characteristicMatrix [Fintype ρ] [Fintype κ] [DecidableEq ι]
    (P : Params ι κ ρ) (s : κ → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∑ r, P.rate r * P.network.src r (Sum.inl i) *
    ((if i = j then 1 else 0) - P.dependentFactor r s * P.network.prod r (Sum.inl j))

/-- At time `t`, an eigenvalue branch of the actual coefficient matrix
`J(s_X,u,t)` along the dependent characteristic has nonzero derivative in `s_X`.

Source: Reis–Kromer–Klipp (2018), Proposition 6. -/
def HasVaryingCharacteristicEigenvalueAt [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] (P : Params ι κ ρ) (X : κ) (t : ℝ) : Prop :=
  ∃ c : ℝ → ℝ → κ → ℝ,
    (∀ s, P.IsDependentCharacteristicTo (marginalTerminal X s) t (c s)) ∧
      ∃ u ∈ Icc 0 t, ∃ eig : ℝ → ℂ, ∃ eig' : ℂ, ∃ s₀ : ℝ,
        s₀ ∈ Icc (0 : ℝ) 1 ∧
          (∀ s, Module.End.HasEigenvalue
            (Matrix.toLin' ((P.characteristicMatrix (c s u)).map Complex.ofReal)) (eig s)) ∧
          HasDerivAt eig eig' s₀ ∧ eig' ≠ 0

end Params

/-- Product-Poisson initial data with positive independent-species means and nonnegative
dependent-species means, using the repository's product Poisson weights.

Source: Reis–Kromer–Klipp (2018), equation (8) and Proposition 2. -/
def IsProductPoissonInitial [Fintype ι] [Fintype κ]
    (q : State ι κ → ℝ) : Prop :=
  ∃ mean : Sum ι κ → ℝ, (∀ i, 0 < mean (Sum.inl i)) ∧
    (∀ d, 0 ≤ mean (Sum.inr d)) ∧ q = poissonWeight mean

/-- The mass function concentrated at `x₀`.

Source: Reis–Kromer–Klipp (2018), equation (8) and Proposition 2. -/
def IsDeterministicAt (q : State ι κ → ℝ) (x₀ : State ι κ) : Prop :=
  q x₀ = 1 ∧ ∀ x, x ≠ x₀ → q x = 0

/-- Deterministic initial data concentrated at one molecule-count state.

Source: Reis–Kromer–Klipp (2018), equation (8) and Proposition 2. -/
def IsDeterministicInitial (q : State ι κ → ℝ) : Prop :=
  ∃ x₀ : State ι κ, IsDeterministicAt q x₀

/-- Deterministic initial data in which every independent species starts with at least one molecule.
Some initial-state restriction is necessary, as the zero-catalyst counterexample to Proposition 6
shows; this uniform positivity condition suffices. For `X → X + Y` with `X₀ = 0`, the `Y` marginal
can be a finite-support point mass rather than `KTB∞`.

Source: Reis–Kromer–Klipp (2018), Proposition 6, with the stated positivity correction. -/
def IsPositiveIndependentDeterministicInitial (q : State ι κ → ℝ) : Prop :=
  ∃ x₀ : State ι κ, (∀ i, 0 < x₀ (Sum.inl i)) ∧ IsDeterministicAt q x₀

/-- The marginal mass function of species `a` at time `t`. -/
noncomputable def marginalMass (p : ℝ → State ι κ → ℝ) (t : ℝ)
    (a : Sum ι κ) (n : ℕ) : ℝ :=
  ∑' x, if x a = n then p t x else 0

/-- Every independent marginal of `p` is Poisson at positive times.

Source: Reis–Kromer–Klipp (2018), Theorem 2. -/
def HasPoissonIndependentMarginals (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ i, IsPoissonMass (marginalMass p t (Sum.inl i))

/-- Every independent marginal of `p` is a convolution of finitely many binomial laws and a Poisson
law at positive times.

Source: Reis–Kromer–Klipp (2018), equation (23) and Theorem 2. -/
def HasBinomialProductPoissonIndependentMarginals (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ i,
    IsBinomialProductPoissonConvolution (marginalMass p t (Sum.inl i))

/-- Every independent marginal of `p` is unimodal at positive times.

Source: Reis–Kromer–Klipp (2018), Theorem 2. -/
def HasUnimodalIndependentMarginals (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ i, IsUnimodalMass (marginalMass p t (Sum.inl i))

namespace Params

/-- At each positive time, every dependent species satisfying the source's varying-eigenvalue
criterion has a `DCP∞` marginal.

Source: Reis–Kromer–Klipp (2018), Proposition 6. -/
def HasDCPInfiniteDependentMarginals [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ X t, 0 < t → P.HasVaryingCharacteristicEigenvalueAt X t →
    IsDCPInfinite (marginalMass p t (Sum.inr X))

/-- At each positive time, every dependent species satisfying the source's varying-eigenvalue
criterion has a `KTB∞` marginal. The initial law must satisfy the positive-independent-count
condition separately.

Source: Reis–Kromer–Klipp (2018), Proposition 6, with the zero-count correction documented in
`IsPositiveIndependentDeterministicInitial`. -/
def HasKTBInfiniteDependentMarginals [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ X t, 0 < t → P.HasVaryingCharacteristicEigenvalueAt X t →
    IsKTBInfinite (marginalMass p t (Sum.inr X))

end Params

/-- **Marginal distributions of hierarchic first-order reaction networks.** Every two-level
hierarchic first-order stochastic reaction network has a probability-valued solution of the chemical
master equation satisfying the characteristic PGF identity. This conjunct does not state the
matrix-exponential or Magnus-series closed form of the characteristic flow.

For a product-Poisson initial law with positive independent-species means and nonnegative dependent
means, every independent-species marginal is Poisson. For arbitrary deterministic initial data,
every independent-species marginal is a convolution of finitely many binomial laws, with potentially
different success probabilities, and a Poisson law. These marginals are unimodal. If an eigenvalue
branch of the independent characteristic coefficient matrix has nonzero derivative in the generating
variable of a dependent species, its marginal is `DCP∞` for product-Poisson initial data. It is
`KTB∞` for deterministic initial data when every independent species starts with at least one
molecule; this extra condition corrects the zero-catalyst counterexample to Proposition 6.

The `DCP∞`, `KTB∞`, `DCP₂`, `KTB₂`, `DCP₃`, and `KTB₃` classes are conditionally multimodal: each
class contains multimodal members, although a particular network need not realize one. For the
deterministic initialization in the source's pure-catalysis example, the marginal is Poisson for
every catalytic rate. Because Definition 6 permits one trial with any generalizing PGF, its `KTB`
classes are correspondingly broad.

In the two-stage transcription–translation model, mRNA is an independent species and therefore has
the corresponding Poisson or finite-binomial-product–Poisson marginal, while protein is a dependent
species to which the varying-eigenvalue criterion applies.

Source: Reis, Kromer and Klipp, Journal of Mathematical Biology 77 (2018), Definitions 2–8,
Propositions 1–3, 6–7, Theorems 1–3 and Example 5,
https://doi.org/10.1007/s00285-018-1205-2. -/
public theorem_wanted marginal_distributions_of_hierarchic_first_order_reaction_networks
    [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]
    (P : Params ι κ ρ) (hP : P.IsHierarchic) :
    (∀ q₀ : State ι κ → ℝ, IsProbabilityMass q₀ →
      ∃ p : ℝ → State ι κ → ℝ, P.IsCharacteristicCMESolution p ∧ p 0 = q₀) ∧
      (∀ p : ℝ → State ι κ → ℝ, P.IsCharacteristicCMESolution p →
        (IsProductPoissonInitial (p 0) →
          HasPoissonIndependentMarginals p ∧ HasUnimodalIndependentMarginals p ∧
            P.HasDCPInfiniteDependentMarginals p) ∧
        (IsDeterministicInitial (p 0) →
          HasBinomialProductPoissonIndependentMarginals p ∧
            HasUnimodalIndependentMarginals p) ∧
        (IsPositiveIndependentDeterministicInitial (p 0) →
          P.HasKTBInfiniteDependentMarginals p)) ∧
      DCPInfiniteConditionallyMultimodal ∧ KTBInfiniteConditionallyMultimodal ∧
      DCPDegreeConditionallyMultimodal 2 ∧ KTBDegreeConditionallyMultimodal 2 ∧
      DCPDegreeConditionallyMultimodal 3 ∧ KTBDegreeConditionallyMultimodal 3

end WantedExt.Biology.SystemsBiology.HierarchicFirstOrderMarginalsWanted
