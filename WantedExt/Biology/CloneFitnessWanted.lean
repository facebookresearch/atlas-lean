/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.CloneFitnessWanted

open MathlibExt.Biology.Dynamics.Replicator
open scoped BigOperators

/-- Mutation indices `i : Fin n` denote clones `i.succ`; `μ i` is the zero-based position,
so the paper's position is `μ i + 1`. The normal clone has position zero. -/
def position {n : ℕ} (μ : Equiv.Perm (Fin n)) : Fin (n + 1) → ℕ :=
  Fin.cases 0 (fun i => (μ i).val + 1)

/-- Every mutation's parent precedes it. -/
def Compatible {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, position μ (p i.succ) < position μ i.succ

/-- Non-normal ancestors, including the current clone, along its parent chain. -/
noncomputable def ancestors {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (i : Fin (n + 1)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => ∃ k ≤ n, (p^[k]) i = j.succ)

/-- Mean-spacing birth times: the `k`-th birth in the order `μ` is at time `(k - 1)/θ`, so the
first mutation is at time zero. -/
noncomputable def birthTime {n : ℕ} (μ : Equiv.Perm (Fin n)) (θ : ℝ)
    (i : Fin n) : ℝ :=
  ((position μ i.succ : ℝ) - 1) / θ

/-- The ancestral fitness estimate `f_i = 1 - θ ∑_j log((ε/(1-ε)) a_{p_j}/a_j) / (n - μ_j + 1)`,
summed over the non-normal ancestors `j` of `i` (`i` included), where `μ_j` is the position of `j`
and `p_j` its parent; the normal clone gets `1`. Skums, Tsyvina and Zelikovsky (2019, Eq. (8))
define it for `θ > 0`, `0 < ε < 1`, positive abundances and an order agreeing with the tree;
elsewhere `log x` means `log |x|`, `log 0 = 0` and `x / 0 = 0`. -/
noncomputable def fitnessEstimate {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ ε : ℝ) (a : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) : ℝ :=
  1 - θ * ∑ j ∈ ancestors p i,
    Real.log (ε / (1 - ε) * ((a (p j.succ) : ℝ) / (a j.succ : ℝ))) /
      ((n : ℝ) - (position μ j.succ : ℝ) + 1)

/-- The product of the normal densities with mean `θ` and standard deviation `ν` (variance
`ν²`) at the rates `rᵢ`: the likelihood of independent normal rates. -/
noncomputable def rateLikelihood {n : ℕ} (θ ν : ℝ) (r : Fin n → ℝ) : ℝ :=
  ∏ i, ProbabilityTheory.gaussianPDFReal θ ⟨ν ^ 2, sq_nonneg ν⟩ (r i)

/-- The next chronological birth time, or sampling time after the final birth. -/
noncomputable def nextTime {n : ℕ} (μ : Equiv.Perm (Fin n)) (t : Fin n → ℝ)
    (τ : ℝ) (i : Fin n) : ℝ :=
  if h : (μ i).val + 1 < n then t (μ.symm ⟨(μ i).val + 1, h⟩) else τ

/-- Shares of a child and its parent under the two-type replicator equation with constant
fitnesses `u` (child) and `v` (parent), starting from child share `ε`: the child's share at time
`t` is `ε e^{ut} / ((1-ε) e^{vt} + ε e^{ut})` and the parent's is the rest (Eq. (11) of the
source, for `0 < ε < 1`). Later births are ignored. -/
noncomputable def twoClonePath (ε u v : ℝ) (t : ℝ) (b : Bool) : ℝ :=
  let child := ε * Real.exp (u * t)
  let parent := (1 - ε) * Real.exp (v * t)
  if b then child / (parent + child) else parent / (parent + child)

/-- The mean-spacing fitting conditions: positive rates that maximize the normal rate
likelihood, the first birth at time zero, each interval to the next birth (or to the sampling
time `τ`) equal to its Poisson mean `1/rᵢ`, normal fitness one, and each observed child share
`a_i/(a_i + a_{p_i})` fitted at time `τ - tᵢ` by the two-clone shares, which solve the replicator
equation. No Poisson probability at a nonintegral mean is asserted. -/
def HeuristicFit {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ ν ε : ℝ) (a : Fin (n + 1) → ℕ)
    (r t : Fin n → ℝ) (τ : ℝ) (f : Fin (n + 1) → ℝ) : Prop :=
  (∀ i, 0 < r i) ∧ IsMaxOn (rateLikelihood θ ν) Set.univ r ∧
  (∀ i, (μ i).val = 0 → t i = 0) ∧
  (∀ i, nextTime μ t τ i - t i = 1 / r i) ∧ f 0 = 1 ∧
  ∀ i : Fin n,
    IsSolution (fun _ b => if b then f i.succ else f (p i.succ))
      (twoClonePath ε (f i.succ) (f (p i.succ))) ∧
    twoClonePath ε (f i.succ) (f (p i.succ)) (τ - t i) true =
      (a i.succ : ℝ) / ((a i.succ : ℝ) + (a (p i.succ) : ℝ))

/-- The state just before the birth of mutation `i`: the all-normal state before the first
birth, otherwise the trajectory after the previous birth at local time `1/θ`, where `z k` is the
trajectory after the `k`-th birth in local time. -/
noncomputable def beforeBirth {n : ℕ} (μ : Equiv.Perm (Fin n)) (θ : ℝ)
    (z : Fin n → ℝ → Fin (n + 1) → ℝ) (i : Fin n) (j : Fin (n + 1)) : ℝ :=
  if (μ i).val = 0 then
    if j = 0 then 1 else 0
  else z ⟨(μ i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (μ i).isLt⟩ (1 / θ) j

/-- Constant-fitness interval solutions with mutation resets: each `z k` solves the replicator
equation with fitnesses `f`, and at each birth a fraction `ε` of the parent's abundance just before
it becomes the child, the parent keeping `1 - ε`. Different intervals are not glued
differentiably. -/
def IntervalModel {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ ε : ℝ) (f : Fin (n + 1) → ℝ)
    (z : Fin n → ℝ → Fin (n + 1) → ℝ) : Prop :=
  (∀ k, IsSolution (fun _ => f) (z k)) ∧
  ∀ (i : Fin n) (j : Fin (n + 1)),
    z (μ i) 0 j =
      if j = i.succ then ε * beforeBirth μ θ z i (p i.succ)
      else if j = p i.succ then (1 - ε) * beforeBirth μ θ z i j
      else beforeBirth μ θ z i j

/-- The product over the mutations of the parent's abundance just before each birth, read from
`z`: the all-normal state before the first birth, otherwise the previous trajectory at local time
`1/θ`. For the interval model at the times of Eq. (7) and the fitnesses of Eq. (8), this is the
source's mutation likelihood, a factor of Eq. (4). -/
noncomputable def mutationLikelihood {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ : ℝ) (z : Fin n → ℝ → Fin (n + 1) → ℝ) : ℝ :=
  ∏ i, beforeBirth μ θ z i (p i.succ)

/-- The sum over the mutations of the logarithm of the parent's abundance just before each
birth, read from `z` as in `mutationLikelihood`. For the interval model at the times of Eq. (7)
and the fitnesses of Eq. (8), this is Eq. (13) of the source. -/
noncomputable def mutationLogLikelihood {n : ℕ} (p : Fin (n + 1) → Fin (n + 1))
    (μ : Equiv.Perm (Fin n)) (θ : ℝ) (z : Fin n → ℝ → Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, Real.log (beforeBirth μ θ z i (p i.succ))

/-- **Closed-form clone fitness from a compatible mutation order, under the mean-spacing
approximation (Proposition 1).** On a finite rooted mutation tree with at least one mutation,
positive observed counts, `θ,ν > 0`, and `0 < ε < 1`, the heuristic fitting conditions uniquely
give rates `θ`, birth times `μ i/θ`, sampling time `n/θ`, and the ancestral logarithmic
fitness formula `fitnessEstimate`, normalized by `f₀ = 1`. Ancestors include the clone itself.
The remaining durations are positive. The residual mutation likelihood is evaluated with
these fitnesses and times in interval-local replicator dynamics with birth resets; its
logarithm is Eq. (13), and a maximum over compatible orders exists. Compatibility is exactly
the ancestor precedence constraint for a single machine with equal-duration slots.

The counts are fixed observations from the source's multinomial sampling model. The source's
time likelihood is a product of Poisson factors with means `1/rᵢ`; the heuristic replaces
intervals by those means, and maximizes the independent normal rate density. A Poisson mean
need not be in its support or maximize its mass. The abundance fit uses auxiliary two-clone
paths and ignores discontinuities from later births. Accordingly this statement characterizes
the heuristic, and makes no assertion that it maximizes the original joint likelihood.

Source: P. Skums, V. Tsyvina and A. Zelikovsky, "Inference of clonal selection in cancer
populations using single-cell sequencing data", Bioinformatics 35 (2019), i398–i407,
Eqs. (2)–(13) and Proposition 1, https://doi.org/10.1093/bioinformatics/btz392. -/
public theorem_wanted heuristicFit_iff_closedForm (n : ℕ) (hn : 0 < n)
    (p : Fin (n + 1) → Fin (n + 1)) (hp₀ : p 0 = 0)
    (hroot : ∀ i, (p^[n]) i = 0) (μ : Equiv.Perm (Fin n)) (hμ : Compatible p μ)
    (θ ν ε : ℝ) (hθ : 0 < θ) (hν : 0 < ν) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (a : Fin (n + 1) → ℕ) (ha : ∀ i, 0 < a i)
    (Z : Equiv.Perm (Fin n) → Fin n → ℝ → Fin (n + 1) → ℝ)
    (hZ : ∀ ρ, Compatible p ρ →
      IntervalModel p ρ θ ε (fitnessEstimate p ρ θ ε a) (Z ρ)) :
    (∀ (r t : Fin n → ℝ) (τ : ℝ) (f : Fin (n + 1) → ℝ),
      HeuristicFit p μ θ ν ε a r t τ f ↔
        r = (fun _ => θ) ∧ t = birthTime μ θ ∧ τ = (n : ℝ) / θ ∧
          f = fitnessEstimate p μ θ ε a) ∧
    fitnessEstimate p μ θ ε a 0 = 1 ∧
    (∀ i : Fin n,
      (n : ℝ) / θ - birthTime μ θ i =
        ((n : ℝ) - (position μ i.succ : ℝ) + 1) / θ ∧
      0 < (n : ℝ) / θ - birthTime μ θ i) ∧
    (∀ ρ, Compatible p ρ ↔
      ∀ i j : Fin n, j ∈ ancestors p i.succ → j ≠ i →
        position ρ j.succ < position ρ i.succ) ∧
    (∀ ρ, Compatible p ρ →
      (∀ i, 0 < beforeBirth ρ θ (Z ρ) i (p i.succ)) ∧
      mutationLogLikelihood p ρ θ (Z ρ) = Real.log (mutationLikelihood p ρ θ (Z ρ))) ∧
    (∃ ρ, Compatible p ρ ∧
      IsMaxOn (fun κ => mutationLogLikelihood p κ θ (Z κ))
        {κ | Compatible p κ} ρ ∧
      IsMaxOn (fun κ => mutationLikelihood p κ θ (Z κ)) {κ | Compatible p κ} ρ)

end WantedExt.Biology.CloneFitnessWanted
