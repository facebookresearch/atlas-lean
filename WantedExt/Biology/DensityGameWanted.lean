/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Replicator
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Matrix.Mul

/-!
# Density games: equilibria and monomorphic stability via the replicator equation

For phenotypes `i : ι` with abundances `x i ≥ 0`, total population `x_T = ∑ j, x j > 0`
and frequencies `y j = x j / x_T`, growth rates `r i > 0`, and a payoff matrix `A` with
all entries `a i j > 0`, the density game of Novak, Chatterjee and Nowak (2013) is

  `ẋ_i = r_i x_i (1 - x_T / K_i)`, `K_i = ∑ j, a i j y j`.

The game payoff `K_i` acts as a frequency-dependent carrying capacity, while `r_i` is the
growth rate at low density. Compare the replicator equation `ẏ_i = y_i (f_i - f̄)` with
fitness `f = fun z => A *ᵥ z` (`MathlibExt.Biology.Dynamics.Replicator`).

## Main statements

* `equilibria_and_monomorphicStability`: the non-trivial equilibria (`x ≠ 0`) of the
  density game are in bijection with the rest points of the replicator equation: at every
  such equilibrium all strategies present earn the common payoff `x_T`, every rest point
  on the simplex lifts to an equilibrium at scale `f̄`, and the scale is pinned, so the
  frequencies determine the equilibrium. The equilibrium set does not depend on the growth
  rates `r`. The monomorphic equilibrium `E i = a i i • e i` is asymptotically stable when
  `a i i > a j i` for every `j ≠ i`. The origin is an unstable equilibrium.

The stability half is proved from Lyapunov's indirect method
(`MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt`): at
`E i` the Jacobian is triangular with negative diagonal entries exactly under the invasion
condition `a i i > a j i`.

## References

* S. Novak, K. Chatterjee and M. A. Nowak, "Density games", J. Theor. Biol. (2013),
  Section 2, Eqs. (2)–(4) and Theorem 1, https://doi.org/10.1016/j.jtbi.2013.05.029.
-/

@[expose] public section

namespace WantedExt.Biology.DensityGameWanted

open Filter Matrix Topology
open MathlibExt.Biology.Dynamics

/-- The total population `x_T = ∑ j, x j`. -/
def totalPop {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ∑ j, x j

/-- The frequencies `y j = x j / x_T`. -/
noncomputable def freq {ι : Type*} [Fintype ι] (x : ι → ℝ) : ι → ℝ :=
  fun j => x j / totalPop x

/-- The frequency-dependent carrying capacity `K i = ∑ j, a i j * y j`, the game payoff
to strategy `i` at frequencies `y`. -/
noncomputable def carryingCapacity {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ)
    (i : ι) : ℝ :=
  ∑ j, A i j * freq x j

/-- The density-game vector field `F x i = r i * x i * (1 - x_T / K i)`. With totalized
division, `F 0 = 0`. -/
noncomputable def densityField {ι : Type*} [Fintype ι] (r : ι → ℝ) (A : Matrix ι ι ℝ)
    (x : ι → ℝ) : ι → ℝ :=
  fun i => r i * x i * (1 - totalPop x / carryingCapacity A x i)

/-- The monomorphic state `E i = a i i • e i`: only phenotype `i` present, at abundance
`a i i`. -/
def monomorphic {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (i : ι) : ι → ℝ :=
  Pi.single i (A i i)

/-- `x` solves `x' = F x` for all times `t ≥ 0`. -/
def IsSolution {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ)
    (x : ℝ → ι → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (F (x t)) t

/-- `x⋆` is an **asymptotically stable** equilibrium of `x' = F x`: it is an equilibrium,
Lyapunov stable, and locally attracting. -/
def IsAsymptoticallyStable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℝ) → ι → ℝ) (xstar : ι → ℝ) : Prop :=
  F xstar = 0 ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsSolution F x → ‖x 0 - xstar‖ < δ →
      ∀ t, 0 ≤ t → ‖x t - xstar‖ < ε) ∧
    ∃ δ > 0, ∀ x : ℝ → ι → ℝ, IsSolution F x → ‖x 0 - xstar‖ < δ →
      Tendsto x atTop (𝓝 xstar)

/-- `x⋆` is an **unstable** equilibrium of `x' = F x`: it is an equilibrium, and some
`ε`-ball is escaped by solutions starting arbitrarily close to `x⋆`. -/
def IsUnstable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ)
    (xstar : ι → ℝ) : Prop :=
  F xstar = 0 ∧ ∃ ε > 0, ∀ δ > 0, ∃ x : ℝ → ι → ℝ, IsSolution F x ∧
    ‖x 0 - xstar‖ < δ ∧ ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - xstar‖

/-- **Density games (Novak–Chatterjee–Nowak 2013, Theorem 1).** For `n ≥ 2` phenotypes
with growth rates `r i > 0` and a payoff matrix `A` with every entry positive: the
non-trivial density-game equilibria are in bijection with the rest points of the
replicator equation with fitness `z ↦ A z` (common payoff `x_T` on the support, scale
pinned at the mean fitness, every simplex rest point lifts); the equilibria do not depend
on `r`. The monomorphic equilibrium `E i = a i i • e i` is asymptotically stable if
`a i i > a j i` for every `j ≠ i`. The origin is an unstable equilibrium.

Source: S. Novak, K. Chatterjee and M. A. Nowak, "Density games",
J. Theor. Biol. (2013), Section 2, Eqs. (2)–(4) and Theorem 1,
https://doi.org/10.1016/j.jtbi.2013.05.029. -/
public theorem_wanted equilibria_and_monomorphicStability {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hn : 2 ≤ Fintype.card ι) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 < A i j) :
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → densityField r A x = 0 →
      ∀ i, x i ≠ 0 → carryingCapacity A x i = totalPop x) ∧
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → densityField r A x = 0 →
      x = Replicator.meanFitness (fun z => A *ᵥ z) (freq x) • freq x) ∧
    (∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 → densityField r A x = 0 →
      Replicator.IsRestPoint (fun z => A *ᵥ z) (freq x)) ∧
    (∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
      Replicator.IsRestPoint (fun z => A *ᵥ z) y →
      densityField r A (Replicator.meanFitness (fun z => A *ᵥ z) y • y) = 0) ∧
    (∀ r' : ι → ℝ, (∀ i, 0 < r' i) → ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ≠ 0 →
      (densityField r A x = 0 ↔ densityField r' A x = 0)) ∧
    (∀ i, (∀ j, j ≠ i → A i i > A j i) →
      IsAsymptoticallyStable (densityField r A) (monomorphic A i)) ∧
    IsUnstable (densityField r A) 0

end WantedExt.Biology.DensityGameWanted
