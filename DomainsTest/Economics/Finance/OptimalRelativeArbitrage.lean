/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.OptimalRelativeArbitrage
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! # Tests for `Domains.Economics.Finance.OptimalRelativeArbitrage` -/

namespace DomainsTest.Economics.Finance.OptimalRelativeArbitrage

open MeasureTheory Domains.Economics.Finance.OptimalRelativeArbitrage

/-- The market weights of capitalizations in the orthant add up to `1`. -/
example {n : ℕ} [NeZero n] (x : Fin n → ℝ) (hx : x ∈ orthant n) : ∑ i, marketWeight x i = 1 := by
  have hpos : 0 < ∑ j, x j :=
    Finset.sum_pos (fun i _ => hx i) Finset.univ_nonempty
  simp only [marketWeight, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- With `H = 0`, `g(x) = x_1 + ⋯ + x_n`. -/
example {n : ℕ} (x : Fin n → ℝ) : terminalPayoff (fun _ => 0) x = ∑ i, x i := by
  simp [terminalPayoff]

/-- Partial derivatives of a constant vanish, so `k = 0` for `H = 0`. -/
example {n : ℕ} (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    killingRate s (fun _ => 0) x = 0 := by
  simp [killingRate, secondPartialDeriv, partialDeriv]

/-- The generator and the operator `L̂` vanish on constants. -/
example {n : ℕ} (b : (Fin n → ℝ) → Fin n → ℝ) (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (c : ℝ) (x : Fin n → ℝ) :
    generator b s (fun _ => c) x = 0 ∧ operatorHat s (fun _ => c) x = 0 := by
  simp [generator, operatorHat, secondPartialDeriv, partialDeriv]

/-- A sure gain is an arbitrage relative to the strategy that only holds the money market. -/
example (T : NNReal) :
    IsRelativeArbitrage (Measure.dirac ()) T (fun _ _ => 2) (fun _ _ => 1) := by
  refine ⟨Filter.Eventually.of_forall fun _ => by norm_num, ?_⟩
  simp

/-- With `b = 0` the market price of risk `s⁻¹ b` vanishes. -/
example {n : ℕ} (s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    marketPriceOfRisk (fun _ _ => 0) s x = 0 :=
  Matrix.mulVec_zero _

end DomainsTest.Economics.Finance.OptimalRelativeArbitrage
