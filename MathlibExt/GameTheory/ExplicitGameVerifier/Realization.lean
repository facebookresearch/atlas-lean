/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExplicitGameVerifier
public import MathlibExt.Analysis.Convex.StdSimplexWeights
public import MathlibExt.GameTheory.MixedNashExistence
public import MathlibExt.GameTheory.MixedNashSupport
public import MathlibExt.GameTheory.LemkeHowson

/-!
# Real realization of rational profiles and expected payoffs

This file bridges exact rational expected payoffs to real mixed payoffs.
A rational simplex is realized by casting each coordinate to `ℝ`.
The cast of `ExplicitGame.rationalExpectedPayoff` is
`MixedNashExistence.expectedPayoff` on the realized game and profiles,
and the cast after `unilateralWeight` replacement is
`MixedNashExistence.pureExpectedPayoff`.
The cast of `ExplicitBimatrix.rowExpected` / `colExpected` and of the pure
row / column payoffs are `LemkeHowsonWanted.bilinPayoff` on the cast
matrices and realized simplices.
No inequality or search claim is made here.
-/

@[expose] public section

namespace Convexity.StdSimplex

open Finset

variable {α : Type*} [Fintype α]

/-- Real realization of a rational simplex by casting each coordinate. -/
public noncomputable def realizeRational (s : StdSimplex ℚ α) : StdSimplex ℝ α :=
  ofWeights (fun a => ((s.weights a : ℚ) : ℝ))
    (fun a => by exact_mod_cast s.nonneg a)
    (by
      have htot := s.total_of_fintype
      calc ∑ a, ((s.weights a : ℚ) : ℝ)
          = (((∑ a, s.weights a : ℚ)) : ℝ) := by push_cast [Rat.cast_sum]; rfl
        _ = 1 := by rw [htot]; simp)

/-- Coordinates of the real realization are the casts. -/
@[simp]
public theorem realizeRational_weights (s : StdSimplex ℚ α) (a : α) :
    (realizeRational s).weights a = ((s.weights a : ℚ) : ℝ) := by
  simp [realizeRational, ofWeights_weights]

end Convexity.StdSimplex

namespace MathlibExt.GameTheory

namespace ExplicitGame

open Convexity

/-- Realized mixed profile obtained by casting each player's rational weights. -/
public noncomputable def realizeProfile (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i)) :
    (i : Fin G.numPlayers) → Convexity.StdSimplex ℝ (G.Strategy i) :=
  fun i => Convexity.StdSimplex.realizeRational (σ i)

/-- The cast rational expected payoff is the real expected payoff on the
realization and the cast game payoffs. -/
public theorem cast_rationalExpectedPayoff (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i))
    (p : Fin G.numPlayers) :
    ((rationalExpectedPayoff G (fun j => ⇑(σ j).weights) p : ℚ) : ℝ) =
      MixedNashExistence.expectedPayoff G.toStrategicGame.payoff
        (realizeProfile G σ) p := by
  simp only [rationalExpectedPayoff, MixedNashExistence.expectedPayoff,
    toStrategicGame_payoff, realizeProfile,
    Convexity.StdSimplex.realizeRational_weights]
  rw [Rat.cast_sum]
  exact Finset.sum_congr rfl fun s _ => by push_cast; rfl

/-- Pointwise cast of the unilateral point-mass replacement: casting the raw
rational `unilateralWeight` family is the dependent `Function.update` of the
realized profile by the real point mass. -/
public theorem unilateralWeight_cast_weights (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i))
    (i : Fin G.numPlayers) (a : G.Strategy i)
    (j : Fin G.numPlayers) (b : G.Strategy j) :
    ((unilateralWeight G (fun k => ⇑(σ k).weights) i a j b : ℚ) : ℝ) =
      ((Function.update (realizeProfile G σ) i
        (Convexity.StdSimplex.single a) j).weights b) := by
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self]
    simp only [unilateralWeight, Function.update_self]
    by_cases hb : b = a
    · subst hb
      simp [Convexity.StdSimplex.single]
    · simp [hb, Convexity.StdSimplex.single]
  · rw [Function.update_of_ne hj]
    simp only [realizeProfile,
      Convexity.StdSimplex.realizeRational_weights]
    simp [unilateralWeight, Function.update_of_ne hj]

/-- The cast rational payoff after pure unilateral replacement is the real
pure-deviation payoff against the realized profile. -/
public theorem cast_unilateralWeight_payoff (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i))
    (i : Fin G.numPlayers) (a : G.Strategy i) :
    ((rationalExpectedPayoff G
      (unilateralWeight G (fun j => ⇑(σ j).weights) i a) i : ℚ) : ℝ) =
      MixedNashExistence.pureExpectedPayoff G.toStrategicGame.payoff
        (realizeProfile G σ) i a := by
  simp only [MixedNashExistence.pureExpectedPayoff]
  simp only [rationalExpectedPayoff, MixedNashExistence.expectedPayoff,
    toStrategicGame_payoff]
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro s _
  have hprod : ((∏ k, unilateralWeight G (fun j => ⇑(σ j).weights) i a k (s k) : ℚ) : ℝ) =
      ∏ k, ((Function.update (realizeProfile G σ) i
        (Convexity.StdSimplex.single a) k).weights (s k)) := by
    rw [Rat.cast_prod]
    exact Finset.prod_congr rfl fun k _ =>
      unilateralWeight_cast_weights G σ i a k (s k)
  rw [Rat.cast_mul, hprod]

end ExplicitGame

namespace ExplicitBimatrix

open Convexity
open MathlibExt.GameTheory.LemkeHowsonWanted

/-- Realized row mixture by casting coordinates. -/
public noncomputable def realizeRow (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows)) :
    Convexity.StdSimplex ℝ (Fin G.rows) :=
  Convexity.StdSimplex.realizeRational x

/-- Realized column mixture by casting coordinates. -/
public noncomputable def realizeCol (G : ExplicitBimatrix)
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) :
    Convexity.StdSimplex ℝ (Fin G.cols) :=
  Convexity.StdSimplex.realizeRational y

/-- Cast rational row value is real `bilinPayoff` on cast matrix and realizations. -/
public theorem cast_rowExpected (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) :
    ((rowExpected G x y : ℚ) : ℝ) =
      bilinPayoff G.realRowPayoff (realizeRow G x) (realizeCol G y) := by
  simp only [rowExpected, bilinPayoff, realRowPayoff, realizeRow, realizeCol,
    Convexity.StdSimplex.realizeRational_weights]
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- Cast rational column value is real `bilinPayoff` on cast matrix and realizations. -/
public theorem cast_colExpected (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) :
    ((colExpected G x y : ℚ) : ℝ) =
      bilinPayoff G.realColPayoff (realizeRow G x) (realizeCol G y) := by
  simp only [colExpected, bilinPayoff, realColPayoff, realizeRow, realizeCol,
    Convexity.StdSimplex.realizeRational_weights]
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- Cast pure-row payoff is real `bilinPayoff` at the point mass. -/
public theorem cast_rowPurePayoff (G : ExplicitBimatrix)
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) (i : Fin G.rows) :
    ((rowPurePayoff G y i : ℚ) : ℝ) =
      bilinPayoff G.realRowPayoff
        (Convexity.StdSimplex.single i) (realizeCol G y) := by
  rw [bilinPayoff_eq_left]
  simp only [rowPurePayoff, realRowPayoff, realizeCol,
    Convexity.StdSimplex.realizeRational_weights]
  rw [Rat.cast_sum]
  have hcollapse : (∑ i' : Fin G.rows, (Convexity.StdSimplex.single i).weights i' *
        (∑ j, (G.rowPayoff i' j : ℝ) * ((y.weights j : ℚ) : ℝ))) =
      ∑ j, (G.rowPayoff i j : ℝ) * ((y.weights j : ℚ) : ℝ) := by
    simp [Convexity.StdSimplex.single, Finsupp.single_apply, ite_mul]
  rw [hcollapse]
  exact Finset.sum_congr rfl fun j _ => by push_cast; ring

/-- Cast pure-column payoff is real `bilinPayoff` at the point mass. -/
public theorem cast_colPurePayoff (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows)) (j : Fin G.cols) :
    ((colPurePayoff G x j : ℚ) : ℝ) =
      bilinPayoff G.realColPayoff (realizeRow G x)
        (Convexity.StdSimplex.single j) := by
  rw [bilinPayoff_eq_right]
  simp only [colPurePayoff, realColPayoff, realizeRow,
    Convexity.StdSimplex.realizeRational_weights]
  rw [Rat.cast_sum]
  have hcollapse : (∑ j' : Fin G.cols, (Convexity.StdSimplex.single j).weights j' *
        (∑ i, ((x.weights i : ℚ) : ℝ) * (G.colPayoff i j' : ℝ))) =
      ∑ i, ((x.weights i : ℚ) : ℝ) * (G.colPayoff i j : ℝ) := by
    simp [Convexity.StdSimplex.single, Finsupp.single_apply, ite_mul]
  rw [hcollapse]
  exact Finset.sum_congr rfl fun i _ => by rw [Rat.cast_mul]

end ExplicitBimatrix

end MathlibExt.GameTheory
