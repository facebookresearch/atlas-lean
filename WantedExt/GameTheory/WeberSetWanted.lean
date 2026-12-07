/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.ShapleyValue
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fintype.Perm

@[expose] public section

open MathlibExt.GameTheory.ShapleyValue
open scoped BigOperators

namespace MathlibExt.GameTheory.WeberSetWanted

/-- Each player receives its marginal contribution to the coalition of its predecessors. -/
def marginalVector {Player : Type*} [Fintype Player] (v : CoopGame Player)
    (σ : Fin (Fintype.card Player) ≃ Player) : Player → ℝ :=
  fun i =>
    let P : Set Player := {j | σ.symm j < σ.symm i}
    v.charFun (insert i P) - v.charFun P

/-- The Weber set is the convex hull of all arrival-order marginal vectors. -/
def weberSet {Player : Type*} [Fintype Player] (v : CoopGame Player) :
    Set (Player → ℝ) :=
  convexHull ℝ (Set.range (marginalVector v))

/-- **Weber set of a normalized transferable-utility cooperative game.** For a finite,
nonempty player type, the Weber set consists exactly of convex combinations of the marginal
vectors of all arrival orders. The coefficients are indexed by orders, are nonnegative,
and sum to one. It is the smallest convex set containing every marginal vector.

Decidable equality on players allows the sums to enumerate all arrival orders.
Normalization is supplied by `CoopGame.empty`. Payoffs are functions `Player → ℝ`, with
pointwise vector-space operations. An arrival order is a bijection
`Fin (Fintype.card Player) ≃ Player`; zero-based position `k` corresponds to arrival position
`k + 1` in the source. At player `σ k`, `marginalVector` subtracts the worth of the players
at positions strictly before `k` from their worth together with `σ k`.

Sources: Hans Peters, *Game Theory: A Multi-Leveled Approach*, 2nd ed., Springer (2015),
chapter 18, §18.1, Definition 18.1, p. 327, and the proof of Theorem 18.3, p. 328,
https://doi.org/10.1007/978-3-662-46950-7_18; Stephen Boyd and Lieven Vandenberghe,
*Convex Optimization*, §2.1.4, pp. 23–24,
https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf. -/
theorem_wanted weberSet_characterization (Player : Type*) [Fintype Player]
    [DecidableEq Player] [Nonempty Player] (v : CoopGame Player) :
    (∀ x : Player → ℝ, x ∈ weberSet v ↔
      ∃ w : (Fin (Fintype.card Player) ≃ Player) → ℝ,
        (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
          (∑ σ, w σ • marginalVector v σ) = x) ∧
    Convex ℝ (weberSet v) ∧
    (∀ σ : Fin (Fintype.card Player) ≃ Player, marginalVector v σ ∈ weberSet v) ∧
    (∀ C : Set (Player → ℝ), Convex ℝ C →
      (∀ σ : Fin (Fintype.card Player) ≃ Player, marginalVector v σ ∈ C) →
        weberSet v ⊆ C)

end MathlibExt.GameTheory.WeberSetWanted
