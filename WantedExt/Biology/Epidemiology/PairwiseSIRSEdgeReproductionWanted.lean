/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Domains.Biology.Epidemiology.PairwiseSIRS
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Block

/-!
# Pairwise SIRS equations and the edge reproduction number

The pair-approximation SIRS equations on a network in which every node has degree `n > 2`
(`Domains.Biology.Epidemiology.PairwiseSIRS.field`): the thresholds of the limit system without
waning, the edge reproduction number given by the next-generation matrix, and the equilibria for
slow waning of immunity. Their well-posedness, the remaining clause of the source's results
that this file follows, is proved as `Domains.Biology.Epidemiology.PairwiseSIRS.wellPosed`, on
the state space `stateSpace n` (the source's region `Δ` of Lemma 2 with `[RR] ≥ 0`) for every
`ε ≥ 0` and on `Δ` for `ε = 0`; `Δ` is not forward invariant for `ε > 0`
(`Domains.Biology.Epidemiology.PairwiseSIRS.not_isForwardInvariant_omega`).

The equilibria below are counted in the state space. `Δ` has the same equilibria for `ε > 0`,
since an equilibrium in `Δ` has `ε[RR] = γ[IR] ≥ 0`. Instability is the negation of the
set-relative Lyapunov stability `AwarenessSISThresholdWanted.LyapunovStable`.

## References

* H. Jardón-Kojakhmetov, C. Kuehn, A. Pugliese and M. Sensi, *A geometric analysis of the SIRS
  epidemiological model on a homogeneous network*, J. Math. Biol. 83 (2021), Article 37,
  Eqs. (1)–(12), Remark 1, Proposition 1, Remark 2 and Proposition 4 with Eq. (31),
  https://doi.org/10.1007/s00285-021-01664-5.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.PairwiseSIRSEdgeReproductionWanted

open Domains.Biology.Epidemiology.PairwiseSIRS
open MathlibExt.Biology.Epidemiology WantedExt.Biology.Epidemiology
open Filter Topology

/-- **Pairwise SIRS equations and the edge reproduction number** (Jardón-Kojakhmetov,
Kuehn, Pugliese and Sensi 2021). Let every node of the network have degree `n > 2`, and let the
infection rate be `β ≥ 0` and the recovery rate `γ > 0`. The pairwise SIRS equations with
waning rate `ε` are `x' = f_ε(x)` for the state `x = ([S], [I], [SS], [SI], [II])`, where
`[S]' = -β[SI] + ε(1 - [S] - [I])`, `[I]' = β[SI] - γ[I]`,
`[SS]' = 2ε(n[S] - [SS] - [SI]) - 2β((n - 1)/n)[SS][SI]/[S]`,
`[SI]' = -(γ + β)[SI] + ε(n[I] - [SI] - [II]) + β((n - 1)/n)([SS][SI] - [SI]²)/[S]` and
`[II]' = 2β[SI] - 2γ[II] + 2β((n - 1)/n)[SI]²/[S]`, each quotient by `[S]` being `0` when
`[S] = 0`. Let `F` be the `3 × 3` matrix that is zero except for the entry `β(n - 1)` in its
first row and column, and `V_ε = [[γ + β, 0, -ε], [-β, 2γ, 0], [0, -2γ, γ + ε]]`. Write `Ω'` for
the states with nonnegative entries, `[S] + [I] ≤ 1`, `[SS] + [SI] ≤ n[S]`,
`[SI] + [II] ≤ n[I]` and `(n[S] - [SS] - [SI]) + (n[I] - [SI] - [II]) ≤ n(1 - [S] - [I])`
(that is `[RR] ≥ 0`). A solution in `Ω'` is a path `x` with `x(t) ∈ Ω'` and `x'(t) = f_ε(x(t))`
for all `t ≥ 0` (one-sided at `t = 0`); distances are in the sup norm. Then:

1. **Linearization.** For every `ε ≥ 0`, in the coordinates `([SI], [II]/2, [IR])` (infected,
   with `[IR] = n[I] - [SI] - [II]`) and `([S], [SS])` (uninfected), the derivative of `f_ε` at
   the disease-free state `(1, 0, n, 0, 0)` is block lower triangular with infected block
   `F - V_ε`.
2. **Thresholds without waning.** With `R₀ = β(n - 2)/γ` and `R₁ = β(n - 1)/(β + γ)`, each of
   `R₀ < 1` and `R₁ < 1` is equivalent to `β(n - 2) < γ`, and each of `R₀ > 1` and `R₁ > 1` is
   equivalent to `β(n - 2) > γ`. The spectral radius of `F V_0⁻¹` is `R₁`; the edge reproduction
   number of part 3 tends to `R₁` as `ε → 0⁺`; and the infected block `F - V_0` at zero waning
   has all its eigenvalues of negative real part exactly when `β(n - 2) < γ`, and an eigenvalue
   of positive real part exactly when `β(n - 2) > γ`.
3. **Edge reproduction number.** For every `ε > 0`, `F` is entrywise nonnegative, `V_ε` is a
   nonsingular M-matrix, and the spectral radius of the next-generation matrix `F V_ε⁻¹` is
   `ρ(F V_ε⁻¹) = β(n - 1)(γ + ε) / (γ(γ + β + ε))`, the edge reproduction number.
4. **Equilibria for slow waning.** If `R₀ > 1`, there are `ε₀ > 0` and `C` such that for every
   `ε` with `0 < ε < ε₀` the equilibria of the equations in `Ω'` are exactly the disease-free
   state and one endemic state `e = ([S]*, [I]*, [SS]*, [SI]*, [II]*)`, with `[I]* > 0`; the
   disease-free state is unstable relative to the solutions in `Ω'` (it is not the case that for
   every `r > 0` some `δ > 0` keeps every solution in `Ω'` that starts within `δ` of it within
   `r` of it for all `t ≥ 0`); and `|[S]* - (n - 1)(γ + β)/((n² - n - 1)β - γ)| ≤ Cε` and
   `|[I]* - ε n((n - 2)β - γ)/(γ((n² - n - 1)β - γ))| ≤ Cε²`. The constants `ε₀` and `C` depend
   on `n`, `β` and `γ` only.

Part 1 follows the proof of the source's Proposition 1, which linearizes at the disease-free
state for `ε > 0`; the source does not state it for `ε = 0`. Part 2 is the source's Eq. (9) with
Remark 1, and its spectral clauses are derived here from part 1 at `ε = 0`. Part 3 is the
source's Proposition 1 with Eq. (12). Part 4 is its Proposition 4 with Eq. (31) and the
instability remark after Remark 7, where the source writes the bounds as `+ O(ε)` and `+ O(ε²)`
as `ε → 0` and counts the equilibria in its region of Lemma 2 rather than in `Ω'`. -/
theorem_wanted pairwiseSIRS_edgeReproductionNumber (n : ℕ) (hn : 2 < n) (β γ : ℝ)
    (hβ : 0 ≤ β) (hγ : 0 < γ) :
    (∀ ε : ℝ, 0 ≤ ε →
      ∃ (C : Matrix (Fin 2) (Fin 3) ℝ) (D : Matrix (Fin 2) (Fin 2) ℝ),
        HasFDerivAt (fun y => toCoords n (field n β γ ε (ofCoords n y)))
          (LinearMap.toContinuousLinearMap
            (Matrix.toLin' (Matrix.fromBlocks (ngmF n β - ngmV β γ ε) 0 C D)))
          (toCoords n (dfe n))) ∧
    ((β * (n - 2) / γ < 1 ↔ β * (n - 2) < γ) ∧ (β * (n - 1) / (β + γ) < 1 ↔ β * (n - 2) < γ) ∧
      (1 < β * (n - 2) / γ ↔ γ < β * (n - 2)) ∧
      (1 < β * (n - 1) / (β + γ) ↔ γ < β * (n - 2)) ∧
      NextGenerationMatrix.R0 (ngmF n β) (ngmV β γ 0) = β * (n - 1) / (β + γ) ∧
      Tendsto (fun ε : ℝ => β * (n - 1) * (γ + ε) / (γ * (γ + β + ε))) (𝓝[>] 0)
        (𝓝 (β * (n - 1) / (β + γ))) ∧
      ((ngmF n β - ngmV β γ 0).IsHurwitz ↔ β * (n - 2) < γ) ∧
      ((∃ μ ∈ spectrum ℂ ((ngmF n β - ngmV β γ 0).map (algebraMap ℝ ℂ)), 0 < μ.re) ↔
        γ < β * (n - 2))) ∧
    (∀ ε : ℝ, 0 < ε →
      (∀ i j, 0 ≤ ngmF n β i j) ∧ (ngmV β γ ε).IsNonsingularMMatrix ∧
      NextGenerationMatrix.R0 (ngmF n β) (ngmV β γ ε) =
        β * (n - 1) * (γ + ε) / (γ * (γ + β + ε))) ∧
    (1 < β * (n - 2) / γ → ∃ ε₀ > 0, ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ e : Fin 5 → ℝ, 0 < e 1 ∧
        {x | x ∈ stateSpace n ∧ field n β γ ε x = 0} = {dfe n, e} ∧
        AwarenessSISThresholdWanted.Unstable (field n β γ ε) (stateSpace n) (dfe n) ∧
        |e 0 - (n - 1) * (γ + β) / ((n ^ 2 - n - 1) * β - γ)| ≤ C * ε ∧
        |e 1 - ε * (n * ((n - 2) * β - γ) / (γ * ((n ^ 2 - n - 1) * β - γ)))| ≤ C * ε ^ 2)

end WantedExt.Biology.Epidemiology.PairwiseSIRSEdgeReproductionWanted
