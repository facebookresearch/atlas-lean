/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticCRNErgodicity
public import MathlibExt.Probability.ProbabilityGeneratingFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Marginal laws of hierarchic first-order reaction networks

This file states the characteristic solution and marginal-distribution classification for a
hierarchic first-order stochastic reaction network. The species are split into an independent
level and a dependent level. A reaction in the independent level consumes at most one independent
molecule, produces at most one independent molecule, and may produce any number of dependent
molecules. Reactions in the dependent level are monomolecular.

The chemical master equation uses the shared stochastic mass-action propensity and firing
conventions. Its solution is recorded through the method-of-characteristics formula for the joint
probability generating function. Product-Poisson initial data means a product law with strictly
positive means for the independent species and nonnegative means for dependent species. This is the
minimal positivity needed to match the positive Poisson parameter in the source's definition of a
discrete compound Poisson law while allowing a dependent species to start at zero. Deterministic
initial data may contain zero molecules.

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

/-- The molecule-count state of independent species `ι` and dependent species `κ`. -/
abbrev State (ι κ : Type*) := Sum ι κ → ℕ

/-- A stochastic reaction network together with its mass-action rate constants. -/
structure Params (ι κ ρ : Type*) where
  /-- The source and product complexes. -/
  network : ReactionNetwork (Sum ι κ) ρ
  /-- The reaction-rate constants. -/
  rate : ρ → ℝ

namespace Params

variable {ι κ ρ : Type*}

/-- A reaction belongs to system I: it consumes only independent species, has order at most one,
produces at most one independent molecule, and may produce any number of dependent molecules. -/
def IsSystemI [Fintype ι] (P : Params ι κ ρ) (r : ρ) : Prop :=
  (∀ d, P.network.src r (Sum.inr d) = 0) ∧
    (∑ i, P.network.src r (Sum.inl i)) ≤ 1 ∧
    (∑ i, P.network.prod r (Sum.inl i)) ≤ 1

/-- A reaction belongs to system II: it involves only dependent species and is monomolecular,
including production from or degradation to the empty complex. -/
def IsSystemII [Fintype κ] (P : Params ι κ ρ) (r : ρ) : Prop :=
  (∀ i, P.network.src r (Sum.inl i) = 0) ∧
    (∀ i, P.network.prod r (Sum.inl i) = 0) ∧
    (∑ d, P.network.src r (Sum.inr d)) ≤ 1 ∧
    (∑ d, P.network.prod r (Sum.inr d)) ≤ 1

/-- The source's two-level hierarchic first-order network assumptions. -/
def IsHierarchic [Fintype ι] [Fintype κ] (P : Params ι κ ρ) : Prop :=
  (∀ r, 0 < P.rate r) ∧ ∀ r, P.IsSystemI r ∨ P.IsSystemII r

/-- A nonnegative mass function of total mass one. -/
def IsProbabilityMass {α : Type*} (q : α → ℝ) : Prop :=
  (∀ x, 0 ≤ q x) ∧ HasSum q 1

/-- The time-dependent chemical master equation for the shared stochastic mass-action propensity.
At each state, the derivative is incoming probability flux minus outgoing probability flux. -/
def IsCMESolution [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → IsProbabilityMass (p t)) ∧
    ∀ t, 0 ≤ t → ∀ x,
      HasDerivAt (fun u => p u x)
        ((∑ r ∈ univ.filter (fun r => P.network.prod r ≤ x),
            p t (P.network.unfire r x) *
              P.network.propensity P.rate r (P.network.unfire r x)) -
          p t x * ∑ r, P.network.propensity P.rate r x) t

/-- The joint probability generating function of a mass function on molecule-count states. -/
noncomputable def jointPGF [Fintype ι] [Fintype κ]
    (q : State ι κ → ℝ) (s : Sum ι κ → ℝ) : ℝ :=
  ∑' x, q x * ∏ a, s a ^ x a

/-- The characteristic vector field associated with the first-order master-equation PDE. -/
noncomputable def characteristicField [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (s : Sum ι κ → ℝ) : Sum ι κ → ℝ :=
  fun a => -∑ r, P.rate r * P.network.src r a *
    ((∏ b, s b ^ P.network.prod r b) - s a)

/-- The scalar term in the characteristic equation for the PGF, contributed by source-free
reactions. -/
noncomputable def characteristicGrowth [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (s : Sum ι κ → ℝ) : ℝ :=
  ∑ r, P.rate r * (if ∑ a, P.network.src r a = 0 then 1 else 0) *
    ((∏ a, s a ^ P.network.prod r a) - 1)

/-- A solution has the source's characteristic representation when its joint PGF at `(s,t)` is its
initial PGF at the foot of a characteristic, multiplied by the integrated source-free factor. -/
def HasCharacteristicRepresentation [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → ∀ s : Sum ι κ → ℝ, (∀ a, s a ∈ Icc (0 : ℝ) 1) →
    ∃ c : ℝ → Sum ι κ → ℝ,
    c t = s ∧
      (∀ u ∈ Icc 0 t, HasDerivAt c (P.characteristicField (c u)) u) ∧
      jointPGF (p t) s = jointPGF (p 0) (c 0) *
        Real.exp (∫ u in (0 : ℝ)..t, P.characteristicGrowth (c u))

/-- An analytical CME solution: a probability-valued master-equation solution with the explicit
method-of-characteristics representation. The hierarchy makes its characteristic system solvable
level by level by matrix exponentials (and a Magnus series in the noncommuting case). -/
def IsAnalyticCMESolution [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  P.IsCMESolution p ∧ P.HasCharacteristicRepresentation p

/-- Product-Poisson initial data with positive independent-species means and nonnegative
dependent-species means, using the repository's product Poisson weights. -/
def IsProductPoissonInitial [Fintype ι] [Fintype κ]
    (q : State ι κ → ℝ) : Prop :=
  ∃ mean : Sum ι κ → ℝ, (∀ i, 0 < mean (Sum.inl i)) ∧
    (∀ d, 0 ≤ mean (Sum.inr d)) ∧ q = poissonWeight mean

/-- Deterministic initial data concentrated at one molecule-count state. -/
def IsDeterministicInitial (q : State ι κ → ℝ) : Prop :=
  ∃ x₀ : State ι κ, q x₀ = 1 ∧ ∀ x, x ≠ x₀ → q x = 0

/-- The marginal mass function of species `a` at time `t`. -/
noncomputable def marginalMass (p : ℝ → State ι κ → ℝ) (t : ℝ)
    (a : Sum ι κ) (n : ℕ) : ℝ :=
  ∑' x, if x a = n then p t x else 0

/-- The ordinary probability generating function of a mass function on `ℕ`. -/
noncomputable def massPGF (q : ℕ → ℝ) (s : ℝ) : ℝ :=
  ∑' n, q n * s ^ n

/-- A Poisson law, expressed by its PGF `exp (λ (s - 1))`, including `λ = 0`. -/
def IsPoissonMass (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ lam : ℝ, 0 ≤ lam ∧
    ∀ s ∈ Icc (0 : ℝ) 1, massPGF q s = Real.exp (lam * (s - 1))

/-- A convolution of a binomial and a Poisson law, expressed by the product of their PGFs. -/
def IsBinomialPoissonConvolution (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ trials : ℕ, ∃ theta lam : ℝ,
    theta ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ lam ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        massPGF q s = (1 - theta + theta * s) ^ trials * Real.exp (lam * (s - 1))

/-- A discrete compound Poisson law whose compounding PGF has infinite degree. -/
def IsDCPInfinite (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ lam : ℝ, ∃ alpha : ℕ → ℝ,
    0 < lam ∧ IsProbabilityMass alpha ∧ alpha 0 = 0 ∧
      (∀ N, ∃ i, N < i ∧ alpha i ≠ 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        massPGF q s = Real.exp (lam * (massPGF alpha s - 1))

/-- A Khatri Type B law whose generalizing PGF has infinite degree. The number of trials may be
zero, as in the source's definition `ν ∈ ℕ₀`. -/
def IsKTBInfinite (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ trials : ℕ, ∃ alpha : ℕ → ℝ,
    IsProbabilityMass alpha ∧ (∀ N, ∃ i, N < i ∧ alpha i ≠ 0) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, massPGF q s = (massPGF alpha s) ^ trials

/-- A coefficient sequence has exact finite degree `N`. -/
def HasExactDegree (alpha : ℕ → ℝ) (N : ℕ) : Prop :=
  alpha N ≠ 0 ∧ ∀ i, N < i → alpha i = 0

/-- A discrete compound Poisson law of exact finite degree `N`. -/
def IsDCPOfDegree (N : ℕ) (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ lam : ℝ, ∃ alpha : ℕ → ℝ,
    0 < lam ∧ IsProbabilityMass alpha ∧ alpha 0 = 0 ∧ HasExactDegree alpha N ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        massPGF q s = Real.exp (lam * (massPGF alpha s - 1))

/-- A Khatri Type B law of exact finite degree `N`. -/
def IsKTBOfDegree (N : ℕ) (q : ℕ → ℝ) : Prop :=
  IsProbabilityMass q ∧ ∃ trials : ℕ, ∃ alpha : ℕ → ℝ,
    IsProbabilityMass alpha ∧ HasExactDegree alpha N ∧
      ∀ s ∈ Icc (0 : ℝ) 1, massPGF q s = (massPGF alpha s) ^ trials

/-- A probability mass function is unimodal if it weakly increases up to some mode and weakly
decreases afterwards. -/
def IsUnimodalMass (q : ℕ → ℝ) : Prop :=
  ∃ mode : ℕ, (∀ n, n < mode → q n ≤ q (n + 1)) ∧
    ∀ n, mode ≤ n → q (n + 1) ≤ q n

/-- The `DCP∞` class is conditionally multimodal: it contains a non-unimodal member. -/
def DCPInfiniteConditionallyMultimodal : Prop :=
  ∃ q : ℕ → ℝ, IsDCPInfinite q ∧ ¬ IsUnimodalMass q

/-- The `KTB∞` class is conditionally multimodal: it contains a non-unimodal member. -/
def KTBInfiniteConditionallyMultimodal : Prop :=
  ∃ q : ℕ → ℝ, IsKTBInfinite q ∧ ¬ IsUnimodalMass q

/-- The exact-degree `DCP` class is conditionally multimodal. -/
def DCPDegreeConditionallyMultimodal (N : ℕ) : Prop :=
  ∃ q : ℕ → ℝ, IsDCPOfDegree N q ∧ ¬ IsUnimodalMass q

/-- The exact-degree `KTB` class is conditionally multimodal. -/
def KTBDegreeConditionallyMultimodal (N : ℕ) : Prop :=
  ∃ q : ℕ → ℝ, IsKTBOfDegree N q ∧ ¬ IsUnimodalMass q

/-- The autonomous characteristic vector field of the dependent, monomolecular subsystem. -/
noncomputable def dependentCharacteristicField [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (s : κ → ℝ) : κ → ℝ :=
  fun d => P.characteristicField (Sum.elim (fun _ => 1) s) (Sum.inr d)

/-- A dependent characteristic ending at `terminal` at time `t`. -/
def IsDependentCharacteristicTo [Fintype ι] [Fintype κ] [Fintype ρ]
    (P : Params ι κ ρ) (terminal : κ → ℝ) (t : ℝ) (c : ℝ → κ → ℝ) : Prop :=
  c t = terminal ∧
    ∀ u ∈ Icc 0 t, HasDerivAt c (P.dependentCharacteristicField (c u)) u

/-- The dependent-variable factor in the independent characteristic coefficient matrix, evaluated
along a dependent characteristic. -/
noncomputable def dependentFactor [Fintype κ] (P : Params ι κ ρ) (r : ρ)
    (s : κ → ℝ) : ℝ :=
  ∏ d, s d ^ P.network.prod r (Sum.inr d)

/-- The coefficient matrix `J(s_dep)` of the independent part of the characteristic system. -/
noncomputable def characteristicMatrix [Fintype ρ] [Fintype κ] [DecidableEq ι]
    (P : Params ι κ ρ) (s : κ → ℝ) : Matrix ι ι ℝ :=
  fun i j => ∑ r, P.rate r * P.network.src r (Sum.inl i) *
    ((if i = j then 1 else 0) - P.dependentFactor r s * P.network.prod r (Sum.inl j))

/-- The terminal dependent generating vector for the marginal of `X`: `s_X = s` and all other
dependent variables equal one. -/
def marginalTerminal [DecidableEq κ] (X : κ) (s : ℝ) : κ → ℝ :=
  fun d => if d = X then s else 1

/-- At time `t`, an eigenvalue branch of the actual coefficient matrix
`J(s_X,u,t)` along the dependent characteristic has nonzero derivative in `s_X`. This is the
source's criterion `∂_(s_X) λ(s_X) ≠ 0`, with the dependence on the two characteristic times kept
explicit. -/
def HasVaryingCharacteristicEigenvalueAt [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] (P : Params ι κ ρ) (X : κ) (t : ℝ) : Prop :=
  ∃ c : ℝ → ℝ → κ → ℝ,
    (∀ s, P.IsDependentCharacteristicTo (marginalTerminal X s) t (c s)) ∧
      ∃ u ∈ Icc 0 t, ∃ eig : ℝ → ℂ, ∃ eig' : ℂ, ∃ s₀ : ℝ,
        s₀ ∈ Icc (0 : ℝ) 1 ∧
          (∀ s, Module.End.HasEigenvalue
            (Matrix.toLin' ((P.characteristicMatrix (c s u)).map Complex.ofReal)) (eig s)) ∧
          HasDerivAt eig eig' s₀ ∧ eig' ≠ 0

/-- Every independent marginal of `p` is Poisson at positive times. -/
def HasPoissonIndependentMarginals (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ i, IsPoissonMass (marginalMass p t (Sum.inl i))

/-- Every independent marginal of `p` is a convolution of a binomial and a Poisson law at positive
times. -/
def HasBinomialPoissonIndependentMarginals (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ i, IsBinomialPoissonConvolution (marginalMass p t (Sum.inl i))

/-- Every independent marginal of `p` is unimodal at positive times. -/
def HasUnimodalIndependentMarginals (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ i, IsUnimodalMass (marginalMass p t (Sum.inl i))

/-- At each positive time, every dependent species satisfying the source's varying-eigenvalue
criterion has a `DCP∞` marginal. -/
def HasDCPInfiniteDependentMarginals [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ X t, 0 < t → P.HasVaryingCharacteristicEigenvalueAt X t →
    IsDCPInfinite (marginalMass p t (Sum.inr X))

/-- At each positive time, every dependent species satisfying the source's varying-eigenvalue
criterion has a `KTB∞` marginal. -/
def HasKTBInfiniteDependentMarginals [Fintype ι] [Fintype κ] [Fintype ρ]
    [DecidableEq ι] [DecidableEq κ] (P : Params ι κ ρ) (p : ℝ → State ι κ → ℝ) : Prop :=
  ∀ X t, 0 < t → P.HasVaryingCharacteristicEigenvalueAt X t →
    IsKTBInfinite (marginalMass p t (Sum.inr X))

/-- **Marginal distributions of hierarchic first-order reaction networks.** Every two-level
hierarchic first-order stochastic reaction network has a probability-valued analytical solution of
the chemical master equation for every initial law. For a product-Poisson initial law with positive
independent-species means and nonnegative dependent-species means, every independent-species
marginal is Poisson; for a deterministic initial law, every
independent-species marginal is a convolution of binomial and Poisson laws. If an eigenvalue branch
of the independent characteristic coefficient matrix `J(s_X,u,t)`, evaluated along the dependent
characteristic, has nonzero derivative in the generating variable of a dependent species `X`, its
marginal is `DCP∞` for product-Poisson initial data and `KTB∞` for
deterministic initial data. The `DCP∞`, `KTB∞`, `DCP₂`, `KTB₂`, `DCP₃`, and `KTB₃` classes
are conditionally multimodal: each class contains multimodal members, although a particular network
need not realize one (the source's pure catalysis example has Poisson marginals for every catalytic
rate).

The characteristic representation is the source's closed form: the dependent block is solved by a
matrix exponential, after which the independent block is a linear time-dependent system, expressed
by an ordinary matrix exponential when its coefficient matrices commute and by the Magnus series
otherwise. In the two-stage transcription–translation model, mRNA is an independent species and
therefore has the corresponding Poisson or binomial–Poisson marginal, while protein is a dependent
species to which the varying-eigenvalue criterion applies.

Source: Reis, Kromer and Klipp, Journal of Mathematical Biology 77 (2018), Definitions 2–8,
Propositions 1–3, 6–7, Theorems 1–3 and Example 5,
https://doi.org/10.1007/s00285-018-1205-2. -/
public theorem_wanted marginal_distributions_of_hierarchic_first_order_reaction_networks
    [Fintype ι] [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ]
    (P : Params ι κ ρ) (hP : P.IsHierarchic) :
    (∀ q₀ : State ι κ → ℝ, IsProbabilityMass q₀ →
      ∃ p : ℝ → State ι κ → ℝ, P.IsAnalyticCMESolution p ∧ p 0 = q₀) ∧
      (∀ p : ℝ → State ι κ → ℝ, P.IsAnalyticCMESolution p →
        (IsProductPoissonInitial (p 0) →
          HasPoissonIndependentMarginals p ∧ HasUnimodalIndependentMarginals p ∧
            P.HasDCPInfiniteDependentMarginals p) ∧
        (IsDeterministicInitial (p 0) →
          HasBinomialPoissonIndependentMarginals p ∧ HasUnimodalIndependentMarginals p ∧
            P.HasKTBInfiniteDependentMarginals p)) ∧
      DCPInfiniteConditionallyMultimodal ∧ KTBInfiniteConditionallyMultimodal ∧
      DCPDegreeConditionallyMultimodal 2 ∧ KTBDegreeConditionallyMultimodal 2 ∧
      DCPDegreeConditionallyMultimodal 3 ∧ KTBDegreeConditionallyMultimodal 3

end Params

end WantedExt.Biology.SystemsBiology.HierarchicFirstOrderMarginalsWanted
