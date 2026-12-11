/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExplicitGameVerifier.Realization
public import MathlibExt.GameTheory.ExplicitGameVerifier.Correctness
public import MathlibExt.GameTheory.ApproximateNash

/-!
# Specification of the rational epsilon-Nash verifiers

Boolean checks against real mixed deviations and native Nash predicates,
for `ExplicitGame` and `ExplicitBimatrix`.
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExplicitGame

open Convexity
open MixedNashExistence

/-- Rational check holds iff epsilon is nonnegative and the negated-cost approximate
predicate holds on the real realization. -/
public theorem isApproxNash_iff_isAdditiveApproxNashCost (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i))
    (ε : ℚ) :
    isApproxNash G σ ε = true ↔
      IsAdditiveApproxNashCost (ε : ℝ)
        (fun i s => -G.toStrategicGame.payoff i s) (realizeProfile G σ) := by
  rw [isApproxNash_eq_true_iff]
  constructor
  · rintro ⟨hε, hPure⟩
    have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε
    refine ⟨hεR, fun i a => ?_⟩
    have h := hPure i a
    have hle : ((rationalExpectedPayoff G
        (unilateralWeight G (fun j => ⇑(σ j).weights) i a) i : ℚ) : ℝ) ≤
        ((rationalExpectedPayoff G (fun j => ⇑(σ j).weights) i : ℚ) : ℝ) +
          (ε : ℝ) := by
      have hcast : ((rationalExpectedPayoff G
          (unilateralWeight G (fun j => ⇑(σ j).weights) i a) i : ℚ) : ℝ) ≤
          (((rationalExpectedPayoff G (fun j => ⇑(σ j).weights) i + ε : ℚ)) : ℝ) := by
        exact_mod_cast h
      rwa [Rat.cast_add] at hcast
    rw [cast_unilateralWeight_payoff G σ i a,
      cast_rationalExpectedPayoff G σ i] at hle
    have e1 : expectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
        (realizeProfile G σ) i =
        -expectedPayoff G.toStrategicGame.payoff (realizeProfile G σ) i :=
      expectedPayoff_neg _ _ i
    have e2 : pureExpectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
        (realizeProfile G σ) i a =
        -pureExpectedPayoff G.toStrategicGame.payoff (realizeProfile G σ) i a :=
      pureExpectedPayoff_neg _ _ i a
    rw [e1, e2]
    linarith
  · rintro ⟨hεR, hPure⟩
    have hε : 0 ≤ ε := by exact_mod_cast hεR
    refine ⟨hε, fun i a => ?_⟩
    have h := hPure i a
    have e1 : expectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
        (realizeProfile G σ) i =
        -expectedPayoff G.toStrategicGame.payoff (realizeProfile G σ) i :=
      expectedPayoff_neg _ _ i
    have e2 : pureExpectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
        (realizeProfile G σ) i a =
        -pureExpectedPayoff G.toStrategicGame.payoff (realizeProfile G σ) i a :=
      pureExpectedPayoff_neg _ _ i a
    rw [e1, e2] at h
    have hle : ((rationalExpectedPayoff G
        (unilateralWeight G (fun j => ⇑(σ j).weights) i a) i : ℚ) : ℝ) ≤
        ((rationalExpectedPayoff G (fun j => ⇑(σ j).weights) i : ℚ) : ℝ) +
          (ε : ℝ) := by
      rw [cast_unilateralWeight_payoff G σ i a,
        cast_rationalExpectedPayoff G σ i]
      linarith
    have hcast : (((rationalExpectedPayoff G
        (unilateralWeight G (fun j => ⇑(σ j).weights) i a) i : ℚ)) : ℝ) ≤
        (((rationalExpectedPayoff G (fun j => ⇑(σ j).weights) i + ε : ℚ)) : ℝ) := by
      rwa [Rat.cast_add]
    exact_mod_cast hcast

/-- Rational check holds iff epsilon is nonnegative as a real and every real mixed
unilateral deviation gains at most epsilon over the realized profile. -/
public theorem isApproxNash_iff_forall_mixed (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i))
    (ε : ℚ) :
    isApproxNash G σ ε = true ↔
      0 ≤ (ε : ℝ) ∧ ∀ (i : Fin G.numPlayers)
        (τ : Convexity.StdSimplex ℝ (G.Strategy i)),
        expectedPayoff G.toStrategicGame.payoff
            (Function.update (realizeProfile G σ) i τ) i ≤
          expectedPayoff G.toStrategicGame.payoff (realizeProfile G σ) i +
            (ε : ℝ) := by
  rw [isApproxNash_iff_isAdditiveApproxNashCost]
  constructor
  · rintro hCost
    have hMixed := (isAdditiveApproxNashCost_iff_forall_mixed (ε : ℝ)
      (fun i s => -G.toStrategicGame.payoff i s) (realizeProfile G σ)).mp hCost
    obtain ⟨hεR, hMixCost⟩ := hMixed
    refine ⟨hεR, fun i τ => ?_⟩
    have h := hMixCost i τ
    have e1 : expectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
        (realizeProfile G σ) i =
        -expectedPayoff G.toStrategicGame.payoff (realizeProfile G σ) i :=
      expectedPayoff_neg _ _ i
    have e2 : expectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
        (Function.update (realizeProfile G σ) i τ) i =
        -expectedPayoff G.toStrategicGame.payoff
          (Function.update (realizeProfile G σ) i τ) i :=
      expectedPayoff_neg _ _ i
    rw [e1, e2] at h
    linarith
  · rintro ⟨hεR, hMixPay⟩
    have hMixCost : ∀ (i : Fin G.numPlayers)
        (τ : Convexity.StdSimplex ℝ (G.Strategy i)),
        expectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
          (realizeProfile G σ) i ≤
          expectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
            (Function.update (realizeProfile G σ) i τ) i + (ε : ℝ) := by
      intro i τ
      have h := hMixPay i τ
      have e1 : expectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
          (realizeProfile G σ) i =
          -expectedPayoff G.toStrategicGame.payoff (realizeProfile G σ) i :=
        expectedPayoff_neg _ _ i
      have e2 : expectedPayoff (fun j s => -G.toStrategicGame.payoff j s)
          (Function.update (realizeProfile G σ) i τ) i =
          -expectedPayoff G.toStrategicGame.payoff
            (Function.update (realizeProfile G σ) i τ) i :=
        expectedPayoff_neg _ _ i
      rw [e1, e2]
      linarith
    exact (isAdditiveApproxNashCost_iff_forall_mixed (ε : ℝ)
      (fun i s => -G.toStrategicGame.payoff i s)
      (realizeProfile G σ)).mpr ⟨hεR, hMixCost⟩

/-- Rational check at zero tolerance holds iff the realization is an exact native
mixed Nash equilibrium. -/
public theorem isApproxNash_zero_iff_isMixedNash (G : ExplicitGame)
    (σ : (i : Fin G.numPlayers) → Convexity.StdSimplex ℚ (G.Strategy i)) :
    isApproxNash G σ 0 = true ↔
      IsMixedNash G.toStrategicGame.payoff (realizeProfile G σ) := by
  have hCost := isApproxNash_iff_isAdditiveApproxNashCost G σ 0
  have hZero : IsAdditiveApproxNashCost ((0 : ℚ) : ℝ)
      (fun i s => -G.toStrategicGame.payoff i s) (realizeProfile G σ) ↔
      IsMixedNash G.toStrategicGame.payoff (realizeProfile G σ) := by
    have h0 : ((0 : ℚ) : ℝ) = 0 := by simp
    rw [h0]
    have h := isAdditiveApproxNashCost_zero_iff_isMixedNash
      (fun i s => -G.toStrategicGame.payoff i s) (realizeProfile G σ)
    have hNeg : (fun i s => -(fun j t => -G.toStrategicGame.payoff j t) i s) =
        G.toStrategicGame.payoff := by
      funext i s
      simp
    rwa [hNeg] at h
  rwa [hZero] at hCost

end ExplicitGame

namespace ExplicitBimatrix

open Convexity
open MathlibExt.GameTheory.LemkeHowsonWanted

/-- Rational bimatrix check holds iff the cast-matrix approximate predicate holds
on the real realizations. -/
public theorem isApproxNash_iff_isAdditiveApproxBimatrixNash (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) (ε : ℚ) :
    isApproxNash G x y ε = true ↔
      IsAdditiveApproxBimatrixNash (ε : ℝ)
        G.realRowPayoff G.realColPayoff (realizeRow G x) (realizeCol G y) := by
  rw [isApproxNash_eq_true_iff]
  constructor
  · rintro ⟨hε, hRow, hCol⟩
    have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε
    refine ⟨hεR, fun i => ?_, fun j => ?_⟩
    · have h := hRow i
      have hle : ((rowPurePayoff G y i : ℚ) : ℝ) ≤
          ((rowExpected G x y : ℚ) : ℝ) + (ε : ℝ) := by
        have hcast : ((rowPurePayoff G y i : ℚ) : ℝ) ≤
            (((rowExpected G x y + ε : ℚ)) : ℝ) := by exact_mod_cast h
        rwa [Rat.cast_add] at hcast
      rw [cast_rowPurePayoff G y i, cast_rowExpected G x y] at hle
      exact hle
    · have h := hCol j
      have hle : ((colPurePayoff G x j : ℚ) : ℝ) ≤
          ((colExpected G x y : ℚ) : ℝ) + (ε : ℝ) := by
        have hcast : ((colPurePayoff G x j : ℚ) : ℝ) ≤
            (((colExpected G x y + ε : ℚ)) : ℝ) := by exact_mod_cast h
        rwa [Rat.cast_add] at hcast
      rw [cast_colPurePayoff G x j, cast_colExpected G x y] at hle
      exact hle
  · rintro ⟨hεR, hRow, hCol⟩
    have hε : 0 ≤ ε := by exact_mod_cast hεR
    refine ⟨hε, fun i => ?_, fun j => ?_⟩
    · have h := hRow i
      rw [← cast_rowPurePayoff G y i, ← cast_rowExpected G x y] at h
      have hcast : ((rowPurePayoff G y i : ℚ) : ℝ) ≤
          (((rowExpected G x y + ε : ℚ)) : ℝ) := by
        rwa [Rat.cast_add]
      exact_mod_cast hcast
    · have h := hCol j
      rw [← cast_colPurePayoff G x j, ← cast_colExpected G x y] at h
      have hcast : ((colPurePayoff G x j : ℚ) : ℝ) ≤
          (((colExpected G x y + ε : ℚ)) : ℝ) := by
        rwa [Rat.cast_add]
      exact_mod_cast hcast

/-- Rational bimatrix check holds iff epsilon is nonnegative as a real and every real
mixed row and column deviation gains at most epsilon. -/
public theorem isApproxNash_iff_forall_mixed (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) (ε : ℚ) :
    isApproxNash G x y ε = true ↔
      0 ≤ (ε : ℝ) ∧
        (∀ x' : Convexity.StdSimplex ℝ (Fin G.rows),
          bilinPayoff G.realRowPayoff x' (realizeCol G y) ≤
            bilinPayoff G.realRowPayoff (realizeRow G x) (realizeCol G y) +
              (ε : ℝ)) ∧
        ∀ y' : Convexity.StdSimplex ℝ (Fin G.cols),
          bilinPayoff G.realColPayoff (realizeRow G x) y' ≤
            bilinPayoff G.realColPayoff (realizeRow G x) (realizeCol G y) +
              (ε : ℝ) := by
  rw [isApproxNash_iff_isAdditiveApproxBimatrixNash]
  exact isAdditiveApproxBimatrixNash_iff_forall_mixed (ε : ℝ)
    G.realRowPayoff G.realColPayoff (realizeRow G x) (realizeCol G y)

/-- Rational bimatrix check at zero tolerance holds iff the realizations form a native
bimatrix Nash equilibrium. -/
public theorem isApproxNash_zero_iff_isBimatrixNash (G : ExplicitBimatrix)
    (x : Convexity.StdSimplex ℚ (Fin G.rows))
    (y : Convexity.StdSimplex ℚ (Fin G.cols)) :
    isApproxNash G x y 0 = true ↔
      IsBimatrixNash G.realRowPayoff G.realColPayoff
        (realizeRow G x) (realizeCol G y) := by
  have hCost := isApproxNash_iff_isAdditiveApproxBimatrixNash G x y 0
  have hZero : IsAdditiveApproxBimatrixNash (((0 : ℚ)) : ℝ)
      G.realRowPayoff G.realColPayoff (realizeRow G x) (realizeCol G y) ↔
      IsBimatrixNash G.realRowPayoff G.realColPayoff
        (realizeRow G x) (realizeCol G y) := by
    have h0 : (((0 : ℚ)) : ℝ) = 0 := by simp
    rw [h0]
    exact isAdditiveApproxBimatrixNash_zero_iff_isBimatrixNash
      G.realRowPayoff G.realColPayoff (realizeRow G x) (realizeCol G y)
  rwa [hZero] at hCost

end ExplicitBimatrix

end MathlibExt.GameTheory
