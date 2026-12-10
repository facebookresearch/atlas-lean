/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Competitive exclusion of prion strains

The nucleated polymerization model in the coordinates `(V, U, W)`, where
`W_i = P_i - x_i U_i` and hence `P_i = W_i + x_i U_i`.
-/

@[expose] public section

namespace WantedExt.Biology.PrionCompetitiveExclusionWanted

open Filter
open scoped Topology

/-- The `n + 1` strains are indexed by `Fin (n + 1)`; index `0` is the source's strain 1. -/
structure Params (n : ℕ) where
  /-- Production rate of normal monomers. -/
  lambda : ℝ
  /-- Degradation rate of normal monomers. -/
  gamma : ℝ
  /-- Recruitment rate of each strain. -/
  tau : Fin (n + 1) → ℝ
  /-- Breakage rate per link of each strain. -/
  beta : Fin (n + 1) → ℝ
  /-- Clearance rate of each strain. -/
  mu : Fin (n + 1) → ℝ
  /-- Nucleus size of each strain. -/
  x : Fin (n + 1) → ℝ

/-- A state `(V, U, W)` of the moment equations. -/
abbrev State (n : ℕ) := ℝ × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)

/-- Total misfolded mass `P_i = W_i + x_i U_i`. -/
noncomputable def mass {n : ℕ} (p : Params n) (z : State n) (i : Fin (n + 1)) : ℝ :=
  z.2.2 i + p.x i * z.2.1 i

/-- The physical state space `X = {V ≥ 0, U_i ≥ 0, P_i - x_i U_i ≥ 0}`. -/
def stateSpace (n : ℕ) : Set (State n) :=
  {z | 0 ≤ z.1 ∧ ∀ i, 0 ≤ z.2.1 i ∧ 0 ≤ z.2.2 i}

/-- System (6) in the coordinates `W_i = P_i - x_i U_i`. -/
noncomputable def field {n : ℕ} (p : Params n) (z : State n) : State n :=
  (p.lambda - p.gamma * z.1 +
      ∑ i, (-p.tau i * z.1 * z.2.1 i + p.beta i * p.x i ^ 2 * z.2.1 i),
    (fun i => p.beta i * z.2.2 i - (p.mu i + p.beta i * p.x i) * z.2.1 i),
    fun i => p.tau i * z.1 * z.2.1 i - (p.mu i + p.beta i * p.x i) * z.2.2 i)

/-- The strain reproduction number `R₀ⁱ = λ β_i τ_i / (γ (μ_i + β_i x_i)²)`. -/
noncomputable def reproductionNumber {n : ℕ} (p : Params n) (i : Fin (n + 1)) : ℝ :=
  p.lambda * p.beta i * p.tau i / (p.gamma * (p.mu i + p.beta i * p.x i) ^ 2)

/-- The largest strain reproduction number, over the finite nonempty set of strains. -/
noncomputable def R0 {n : ℕ} (p : Params n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (reproductionNumber p)

/-- The disease-free equilibrium `(λ / γ, 0, 0)`. -/
noncomputable def diseaseFree {n : ℕ} (p : Params n) : State n :=
  (p.lambda / p.gamma, 0, 0)

/-- The single-strain equilibrium with the source's formulas for `V*`, `U_i*` and `P_i*`;
its `W_i*` coordinate is `P_i* - x_i U_i*`, and every other strain is absent. -/
noncomputable def endemic {n : ℕ} (p : Params n) (i : Fin (n + 1)) : State n :=
  let numerator := p.lambda * p.beta i * p.tau i -
    p.gamma * (p.mu i + p.beta i * p.x i) ^ 2
  let U := numerator / (p.mu i * p.tau i * (p.mu i + 2 * p.beta i * p.x i))
  let P := numerator / (p.mu i * p.beta i * p.tau i)
  ((p.mu i + p.beta i * p.x i) ^ 2 / (p.beta i * p.tau i),
    (fun j => if j = i then U else 0),
    fun j => if j = i then P - p.x i * U else 0)

/-- Lyapunov stability relative to initial states in `D`, for forward integral curves.
At time zero the derivative is taken within `[0, ∞)`. -/
def IsLyapunovStable {n : ℕ} (p : Params n) (D : Set (State n)) (e : State n) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ z : ℝ → State n,
    IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0) → z 0 ∈ D →
      dist (z 0) e < δ → ∀ t, 0 ≤ t → dist (z t) e < ε

/-- An equilibrium in `D` that is Lyapunov stable relative to `D` and attracts every
forward solution starting in `D`. -/
def IsGloballyAsymptoticallyStable {n : ℕ} (p : Params n)
    (D : Set (State n)) (e : State n) : Prop :=
  e ∈ D ∧ field p e = 0 ∧ IsLyapunovStable p D e ∧
    ∀ z : ℝ → State n, IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0) →
      z 0 ∈ D → Tendsto z atTop (𝓝 e)

/-- **Competitive exclusion in the nucleated polymerization model.** For finitely many,
nonempty strains and strictly positive parameters, every initial state in `X` has a unique
forward solution remaining in `X`. With distinct strain reproduction numbers and
`R₀ = max_i R₀ⁱ`, the disease-free equilibrium is globally asymptotically stable on `X` when
`R₀ ≤ 1`. Every strain with `R₀ⁱ > 1` has the single-strain endemic equilibrium `endemic p i`.
If `R₀ > 1` and strain 1 attains the maximum, its equilibrium is globally asymptotically
stable on `X ∩ {U₁ > 0, P₁ > 0}`. It is the only equilibrium in `X` that is Lyapunov stable
relative to `X`, so the strain with the largest reproduction number alone propagates stably.

The source's positive solutions are interpreted as nonnegative solutions on its closed
state space: a strain initially absent stays absent. Uniqueness compares curves only on
`[0, ∞)`. The indexing `Fin (n + 1)` supplies the source's finite nonempty strain set, with
index `0` representing strain 1.

Source: P. Lemarre, L. Pujo-Menjouet and S. S. Sindi, "Generalizing a mathematical model of
prion aggregation allows strain coexistence and co-stability by including a novel misfolded
species", Journal of Mathematical Biology 78 (2019), 465–495, Section 2, System (6),
Theorem 1 and Appendix A. https://doi.org/10.1007/s00285-018-1280-4 -/
theorem_wanted competitive_exclusion (n : ℕ) (p : Params n)
    (hLambda : 0 < p.lambda) (hGamma : 0 < p.gamma)
    (hTau : ∀ i, 0 < p.tau i) (hBeta : ∀ i, 0 < p.beta i)
    (hMu : ∀ i, 0 < p.mu i) (hNucleus : ∀ i, 0 < p.x i) :
    (∀ z₀ ∈ stateSpace n, ∃ z : ℝ → State n, z 0 = z₀ ∧
      IsIntegralCurveOn z (fun _ => field p) (Set.Ici 0) ∧
      (∀ t, 0 ≤ t → z t ∈ stateSpace n) ∧
      ∀ y : ℝ → State n, IsIntegralCurveOn y (fun _ => field p) (Set.Ici 0) →
        y 0 = z₀ → Set.EqOn y z (Set.Ici 0)) ∧
    ∀ hdistinct : Function.Injective (reproductionNumber p),
    (R0 p ≤ 1 → IsGloballyAsymptoticallyStable p (stateSpace n) (diseaseFree p)) ∧
    (∀ i, 1 < reproductionNumber p i →
      endemic p i ∈ stateSpace n ∧ field p (endemic p i) = 0 ∧
      0 < (endemic p i).1 ∧ 0 < (endemic p i).2.1 i ∧ 0 < mass p (endemic p i) i) ∧
    (1 < R0 p → reproductionNumber p 0 = R0 p →
      IsGloballyAsymptoticallyStable p
        {z ∈ stateSpace n | 0 < z.2.1 0 ∧ 0 < mass p z 0} (endemic p 0) ∧
      ∀ e ∈ stateSpace n, field p e = 0 →
        IsLyapunovStable p (stateSpace n) e → e = endemic p 0)

end WantedExt.Biology.PrionCompetitiveExclusionWanted
