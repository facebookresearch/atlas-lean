/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Visit-and-return metapopulation SIR equations and reproduction number -/

@[expose] public section

namespace WantedExt.Biology.VisitAndReturnSIRWanted

open Matrix MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Net travel of a compartment indexed by (current location, fixed residence). -/
noncomputable def travel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (r : ℝ) (X : ι × ι → ℝ) : ι × ι → ℝ :=
  fun (i, j) => if i = j then
    -X (i, i) * ∑ k ∈ Finset.univ.erase i, l k i +
      r * ∑ k ∈ Finset.univ.erase i, X (k, i)
  else l i j * X (j, j) - r * X (i, j)

/-- New infections use all infectives and all people physically present in the region. -/
noncomputable def newInfections {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (S I R : ι × ι → ℝ) : ι × ι → ℝ :=
  fun (i, j) => β i * S (i, j) *
    ((∑ k, I (i, k)) / ∑ k, (S (i, k) + I (i, k) + R (i, k)))

/-- Susceptible equations, with recruitment only into the home compartment. -/
noncomputable def susceptibleRHS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν β : ι → ℝ) (l : Matrix ι ι ℝ) (r μ : ℝ)
    (S I R : ι × ι → ℝ) : ι × ι → ℝ :=
  fun (i, j) => (if i = j then ν i else 0) - newInfections β S I R (i, j) +
    travel l r S (i, j) - μ * S (i, j)

/-- Infected equations, including progression and natural and disease mortality. -/
noncomputable def infectedRHS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (l : Matrix ι ι ℝ) (r μ δ γ : ℝ)
    (S I R : ι × ι → ℝ) : ι × ι → ℝ :=
  fun p => newInfections β S I R p - γ * I p + travel l r I p - (μ + δ) * I p

/-- Removed equations, with progression, travel, natural and disease-induced mortality. -/
noncomputable def removedRHS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) (I R : ι × ι → ℝ) : ι × ι → ℝ :=
  fun p => γ * I p + travel l r R p - (μ + δ) * R p

/-- The infection block for one current location; every column is the same vector. -/
noncomputable def infectionBlock {ι : Type*} [Fintype ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) (i : ι) : Matrix ι ι ℝ :=
  vecMulVec (fun j => β i * S (i, j) / ∑ k, S (i, k)) (fun _ => 1)

/-- Direct sum of the location blocks, ordered by (location, residence). -/
noncomputable def infectionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  fun (i, j) (a, b) => if i = a then infectionBlock β S i j b else 0

/-- Loss and travel transitions within each fixed residence label. -/
noncomputable def transitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) : Matrix (ι × ι) (ι × ι) ℝ :=
  fun (i, j) (a, b) => if (i, j) = (a, b) then
    γ + μ + δ + (if i = j then ∑ k ∈ Finset.univ.erase i, l k i else r)
  else if j = b ∧ a = b then -l i j
  else if j = b ∧ i = j then -r
  else 0

/-- The next-generation reproduction number `ρ(F V⁻¹)` of the visit-and-return SIR model, where
`F` is the infection matrix at the susceptible state `S` and `V` is the transition matrix. -/
noncomputable def reproductionNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (S : ι × ι → ℝ) (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) : ℝ :=
  R0 (infectionMatrix β S) (transitionMatrix l r μ δ γ)

/-- Embed regional populations into their home compartments, with no visitors. -/
def atHome {ι : Type*} [DecidableEq ι] (X : ι → ℝ) : ι × ι → ℝ :=
  fun (i, j) => if i = j then X i else 0

/-- **Visit-and-return SIR linearization and reproduction number.** Regions are finite and
nonempty, rates are nonnegative, and `κ = γ + μ + δ > 0`. The disease-free state is
`(S*, 0, 0)`, with positive population in every location and stationary susceptible equations.
Thus `N* = S*`. The infected Jacobian is `F - V`; the location blocks of `F` have identical
columns and rank at most one (exactly one when their column vector is nonzero). The transition
matrix has nonpositive off-diagonal entries and column sums `κ`, is a nonsingular M-matrix,
and has an entrywise nonnegative inverse. Its next-generation reproduction number is
`ρ(F V⁻¹)`.

With no travel and uniform transmission, it equals `β / κ`. With no travel (`l = 0`, `r = 0`)
and uniform transmission `β₀`, states with no visitors satisfy the regional frequency-dependent
SIR equations, with natural and disease-induced mortality in both the infected and removed
classes.

Source: A. Isdory, E. W. Mureithi and D. J. T. Sumpter, "The impact of human mobility on HIV
transmission in Kenya", PLoS ONE 10 (2015), e0142805, Eqs. (1)–(8) and Theorem 1,
https://doi.org/10.1371/journal.pone.0142805. -/
theorem_wanted visitAndReturn_reproductionNumber
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (ν β : ι → ℝ) (l : Matrix ι ι ℝ) (r μ δ γ : ℝ) (Sstar : ι × ι → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hβ : ∀ i, 0 ≤ β i) (hl : ∀ i j, 0 ≤ l i j)
    (hr : 0 ≤ r) (hμ : 0 ≤ μ) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (hκ : 0 < γ + μ + δ) (hS : ∀ p, 0 ≤ Sstar p)
    (hN : ∀ i, 0 < ∑ k, Sstar (i, k))
    (hDFE : susceptibleRHS ν β l r μ Sstar 0 0 = 0) :
    let F := infectionMatrix β Sstar
    let V := transitionMatrix l r μ δ γ
    HasFDerivAt (fun I => infectedRHS β l r μ δ γ Sstar I 0)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (F - V))) 0 ∧
    (∀ i j k, infectionBlock β Sstar i j k =
      β i * Sstar (i, j) / ∑ q, Sstar (i, q)) ∧
    (∀ i, (infectionBlock β Sstar i).rank ≤ 1 ∧
      ((∃ j, β i * Sstar (i, j) ≠ 0) → (infectionBlock β Sstar i).rank = 1)) ∧
    (∀ p q, 0 ≤ F p q) ∧
    (∀ p, ∑ q, V q p = γ + μ + δ) ∧
    V.IsNonsingularMMatrix ∧ IsUnit V ∧ (∀ p q, 0 ≤ V⁻¹ p q) ∧
    reproductionNumber β Sstar l r μ δ γ =
      (spectralRadius ℂ ((F * V⁻¹).map (algebraMap ℝ ℂ))).toReal ∧
    (∀ β₀ : ℝ, (∀ i, β i = β₀) → (∀ i j, i ≠ j → l i j = 0) → r = 0 →
      reproductionNumber β Sstar l r μ δ γ = β₀ / (γ + μ + δ)) ∧
    (∀ (β₀ : ℝ) (s i z : ι → ℝ),
      susceptibleRHS ν (fun _ => β₀) 0 0 μ (atHome s) (atHome i) (atHome z) =
        atHome (fun a => ν a - β₀ * s a * (i a / (s a + i a + z a)) - μ * s a) ∧
      infectedRHS (fun _ => β₀) 0 0 μ δ γ (atHome s) (atHome i) (atHome z) =
        atHome (fun a => β₀ * s a * (i a / (s a + i a + z a)) -
          γ * i a - (μ + δ) * i a) ∧
      removedRHS 0 0 μ δ γ (atHome i) (atHome z) =
        atHome (fun a => γ * i a - (μ + δ) * z a))

end WantedExt.Biology.VisitAndReturnSIRWanted
