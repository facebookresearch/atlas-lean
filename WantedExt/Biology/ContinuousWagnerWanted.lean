/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Nat.Find
public import Mathlib.Topology.MetricSpace.Contracting

/-! # Continuous Wagner network development and viability -/

@[expose] public section

namespace WantedExt.Biology.ContinuousWagnerWanted

open Filter
open scoped Topology

/-- Expression vectors with each coordinate in `[-1, 1]`, equipped with the Euclidean norm. -/
def expressionCube (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {S | ∀ i, S i ∈ Set.Icc (-1) 1}

/-- Each regulatory weight lies in `[-1, 1]`. -/
def AdmissibleNetwork {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  ∀ i j, W i j ∈ Set.Icc (-1) 1

/-- The continuous Wagner response with gain `a`, `f_a(x) = 2 / (1 + e^{-a x}) - 1`. -/
noncomputable def response (a x : ℝ) : ℝ :=
  2 / (1 + Real.exp (-a * x)) - 1

/-- One discrete developmental step, applying the response to each weighted input. -/
noncomputable def development {N : ℕ} (a : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (S : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i => response a (∑ j, W i j * S j))

/-- The expression trajectory `S_t`, the `t`-fold iterate of one developmental step
(`development a W`) started from `S₀` at time zero. -/
noncomputable def trajectory {N : ℕ} (a : ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (S₀ : EuclideanSpace ℝ (Fin N)) (t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (development a W)^[t] S₀

/-- Squared coordinate distance divided by `4N`; the model assumes `N > 0`. -/
noncomputable def normalizedSquaredDistance {N : ℕ}
    (X Y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (∑ i, (X i - Y i) ^ 2) / (4 * (N : ℝ))

/-- Mean of the last `τ` vectors, at times `t + 1 - τ, …, t`, for `0 < τ ≤ t`. -/
noncomputable def rollingMean {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N))
    (τ t : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (1 / (τ : ℝ)) • ∑ k ∈ Finset.range τ, S (t + 1 - τ + k)

/-- The displayed variation formula: `τ + 1` distances at times `t - τ, …, t`,
divided by `τ`. Only complete windows, with `τ ≤ t`, are used for viability; at `τ = 0` the
division gives `0`, by the convention `x / 0 = 0`. -/
noncomputable def rollingVariation {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N))
    (τ t : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (τ + 1),
    normalizedSquaredDistance (S (t - τ + k)) (rollingMean S τ t)) / (τ : ℝ)

/-- A complete window passes the strict variation test by the developmental horizon.
The simulation defaults are `τ = 10`, `σ = 10⁻⁴`, and `Lmax = 100`. -/
def Viable {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N)) (τ : ℕ := 10)
    (σ : ℝ := 1 / 10000) (Lmax : ℕ := 100) : Prop :=
  ∃ t, τ ≤ t ∧ t ≤ Lmax ∧ rollingVariation S τ t < σ

/-- The earliest time at which a viable trajectory passes the complete-window test. -/
noncomputable def developmentalPathLength {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N))
    (τ : ℕ) (σ : ℝ) (Lmax : ℕ) (h : Viable S τ σ Lmax) : ℕ := by
  classical
  exact Nat.find h

/-- The finite stopping expression; the variation test does not assert an exact fixed point. -/
noncomputable def finalExpression {N : ℕ} (S : ℕ → EuclideanSpace ℝ (Fin N))
    (τ : ℕ) (σ : ℝ) (Lmax : ℕ) (h : Viable S τ σ Lmax) : EuclideanSpace ℝ (Fin N) :=
  S (developmentalPathLength S τ σ Lmax h)

/-- Diploid mating takes the elementwise average of the parental regulatory networks. -/
noncomputable def offspringNetwork {N : ℕ} (W W' : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => (W i j + W' i j) / 2

/-- For positive gain, the continuous Wagner response is a bounded, odd, strictly increasing
sigmoid with derivative bounded by `a / 2`. Development preserves the expression cube.
If `(a / 2) ‖W‖₂ < 1`, development contracts in the Euclidean norm, zero is its unique fixed
point, and every trajectory from the cube converges to zero and eventually passes every
positive-tolerance viability test with a positive, fixed window. Any nonzero fixed point,
and hence any nonzero stable fixed expression pattern, requires `(a / 2) ‖W‖₂ ≥ 1`.

The norm is the operator norm of `Matrix.toEuclideanCLM W`. The displayed variation formula
has `τ + 1` summands divided by `τ`, while its mean uses the last `τ` vectors; these literal
conventions are retained and complete windows are required. Positive `N`, window and tolerance
exclude zero denominators and an impossible strict zero-tolerance test. Zero denotes the
asymptotic final state; `finalExpression` need not equal zero at a finite stopping time.

Source: M. O. Carneiro, C. H. Taubes and D. L. Hartl, "Model transcriptional networks with
continuously varying expression levels", BMC Evolutionary Biology 11 (2011), 363,
Background and Methods, Equations (1)–(3), and Results and Discussion,
https://doi.org/10.1186/1471-2148-11-363. -/
theorem_wanted continuousWagner_development_and_viability (N : ℕ) (hN : 0 < N)
    (a : ℝ) (ha : 0 < a) (W : Matrix (Fin N) (Fin N) ℝ) (hW : AdmissibleNetwork W) :
    (∀ x, response a x = Real.tanh (a * x / 2)) ∧
    (∀ x, response a (-x) = -response a x) ∧
    StrictMono (response a) ∧
    Set.range (response a) = Set.Ioo (-1) 1 ∧
    (Differentiable ℝ (response a) ∧ ∀ x, |deriv (response a) x| ≤ a / 2) ∧
    Set.MapsTo (development a W) (expressionCube N) (expressionCube N) ∧
    (∀ X ∈ expressionCube N, ∀ Y ∈ expressionCube N,
      normalizedSquaredDistance X Y ∈ Set.Icc 0 1) ∧
    ((a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖ < 1 →
      ContractingWith (Real.toNNReal ((a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖))
        (development a W) ∧
      (∀ S, Function.IsFixedPt (development a W) S ↔ S = 0) ∧
      ∀ S₀ ∈ expressionCube N,
        Tendsto (trajectory a W S₀) atTop (𝓝 0) ∧
        ∀ τ : ℕ, 0 < τ → ∀ σ : ℝ, 0 < σ →
          ∃ T : ℕ, τ ≤ T ∧
            (∀ t, T ≤ t → rollingVariation (trajectory a W S₀) τ t < σ) ∧
            ∀ Lmax, T ≤ Lmax → Viable (trajectory a W S₀) τ σ Lmax) ∧
    (∀ S ∈ expressionCube N, Function.IsFixedPt (development a W) S → S ≠ 0 →
      1 ≤ (a / 2) * ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℝ) W‖)

end WantedExt.Biology.ContinuousWagnerWanted
