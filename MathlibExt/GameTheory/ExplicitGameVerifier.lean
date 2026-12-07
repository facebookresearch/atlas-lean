/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import MathlibExt.Analysis.Convex.StdSimplex
public import MathlibExt.GameTheory.ExplicitGame

/-!
# Computable rational verifiers for explicit games

This file computes the two rational checks: exact expected payoffs and the ordinary
additive epsilon-Nash `Bool` verifiers for `ExplicitGame` and `ExplicitBimatrix`.
Checking a supplied rational profile is distinct from finding a rational equilibrium,
and no runtime bound is claimed.

Source: Roughgarden CS364A Lecture 20 §2; ordinary additive epsilon as in
Papadimitriou, *Algorithmic Game Theory* §2.6.6.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExplicitGame

/-- **Exact rational expected payoff.** Given raw rational action weights `w`, one weight
per pure action of each player, the expected payoff of player `p`: the sum over all
finite pure profiles `s` of `(∏ i, w i (s i)) * payoff p s`. -/
public def rationalExpectedPayoff (G : ExplicitGame)
    (w : (i : Fin G.numPlayers) → G.Strategy i → ℚ) (p : Fin G.numPlayers) : ℚ :=
  ∑ s : G.Profile, (∏ i, w i (s i)) * G.payoff p s

/-- Point-mass replacement of player `i`'s weights at pure action `a`. -/
public def unilateralWeight (G : ExplicitGame)
    (w : (i : Fin G.numPlayers) → G.Strategy i → ℚ)
    (i : Fin G.numPlayers) (a : G.Strategy i) :
    (j : Fin G.numPlayers) → G.Strategy j → ℚ :=
  Function.update w i fun b => if b = a then 1 else 0

/-- **Computable ordinary additive epsilon-Nash check.** Given a typed family `σ` of
rational probability simplices and a rational `ε`, check `0 ≤ ε` and, for every player
`i` and pure action `a`, that deviating just player `i` to the point mass on `a` gains
at most `ε` over the current exact rational expected payoff. This checks the supplied
profile; it does not search for an equilibrium. -/
public def isApproxNash (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i))
    (ε : ℚ) : Bool :=
  decide (0 ≤ ε ∧ ∀ (i : Fin G.numPlayers) (a : G.Strategy i),
    rationalExpectedPayoff G
      (unilateralWeight G (fun j => ⇑(σ j).weights) i a) i ≤
      rationalExpectedPayoff G (fun j => ⇑(σ j).weights) i + ε)

/-- What `ExplicitGame.isApproxNash` decides: nonnegativity of `ε` plus all pure-action
gain inequalities under exact rational arithmetic. -/
public theorem isApproxNash_eq_true_iff (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i))
    (ε : ℚ) :
    isApproxNash G σ ε = true ↔
      (0 ≤ ε ∧ ∀ (i : Fin G.numPlayers) (a : G.Strategy i),
        rationalExpectedPayoff G
          (unilateralWeight G (fun j => ⇑(σ j).weights) i a) i ≤
          rationalExpectedPayoff G (fun j => ⇑(σ j).weights) i + ε) := by
  simp [isApproxNash]

/-- A negative `ε` is always rejected. -/
public theorem isApproxNash_neg_eps (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i))
    (ε : ℚ) (h : ε < 0) : isApproxNash G σ ε = false := by
  have hnn : ¬ (0 ≤ ε) := not_le.mpr h
  simp [isApproxNash, hnn]

end ExplicitGame

namespace ExplicitBimatrix

/-- **Exact rational expected payoff of the row player** at typed simplex vectors `x`
and `y`: `∑ i, ∑ j, x i * y j * rowPayoff i j`. -/
public def rowExpected (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) : ℚ :=
  ∑ i, ∑ j, x.weights i * y.weights j * G.rowPayoff i j

/-- **Exact rational expected payoff of the column player** at `x` and `y`:
`∑ i, ∑ j, x i * y j * colPayoff i j`. -/
public def colExpected (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) : ℚ :=
  ∑ i, ∑ j, x.weights i * y.weights j * G.colPayoff i j

/-- **Exact payoff of pure row `i` against mixed `y`.** -/
public def rowPurePayoff (G : ExplicitBimatrix)
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) (i : Fin G.rows) : ℚ :=
  ∑ j, y.weights j * G.rowPayoff i j

/-- **Exact payoff of pure column `j` against mixed `x`.** -/
public def colPurePayoff (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows)) (j : Fin G.cols) : ℚ :=
  ∑ i, x.weights i * G.colPayoff i j

/-- **Computable ordinary additive epsilon-Nash check for bimatrix games.** Using the
native rational matrices directly, check `0 ≤ ε` together with both the pure-row gain
inequalities (each pure row against `y` gains at most `ε` over `rowExpected`) and the
pure-column gain inequalities (each pure column against `x` gains at most `ε` over
`colExpected`). This checks the supplied pair; it does not search for an equilibrium. -/
public def isApproxNash (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) (ε : ℚ) : Bool :=
  decide (0 ≤ ε ∧ (∀ i : Fin G.rows, rowPurePayoff G y i ≤ rowExpected G x y + ε) ∧
    (∀ j : Fin G.cols, colPurePayoff G x j ≤ colExpected G x y + ε))

/-- What `ExplicitBimatrix.isApproxNash` decides: nonnegativity of `ε` plus both
pure-row and pure-column gain inequalities. -/
public theorem isApproxNash_eq_true_iff (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) (ε : ℚ) :
    isApproxNash G x y ε = true ↔
      (0 ≤ ε ∧ (∀ i : Fin G.rows, rowPurePayoff G y i ≤ rowExpected G x y + ε) ∧
        (∀ j : Fin G.cols, colPurePayoff G x j ≤ colExpected G x y + ε)) := by
  simp [isApproxNash]

/-- A negative `ε` is always rejected. -/
public theorem isApproxNash_neg_eps (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) (ε : ℚ)
    (h : ε < 0) : isApproxNash G x y ε = false := by
  have hnn : ¬ (0 ≤ ε) := not_le.mpr h
  simp [isApproxNash, hnn]

end ExplicitBimatrix

end MathlibExt.GameTheory
