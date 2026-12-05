/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fin.VecNotation

/-!
# Threshold of the human–snail schistosomiasis cycle

The six-compartment model, its disease-free stability threshold and treatment elasticity.
-/

@[expose] public section

namespace WantedExt.Biology.SchistosomiasisThresholdWanted

open Filter Topology

/-- The coordinates are `(S_H, I_B, M, S_S, I_S, P)`. -/
abbrev State := Fin 6 → ℝ

/-- Recruitment, mortality, recovery, transmission and larval-output parameters. -/
structure Params where
  ΛH : ℝ
  ΛS : ℝ
  μH : ℝ
  μS : ℝ
  μM : ℝ
  μP : ℝ
  dB : ℝ
  dS : ℝ
  ω : ℝ
  βP : ℝ
  βM : ℝ
  P₀ : ℝ
  M₀ : ℝ
  ε : ℝ
  NE : ℝ
  γ : ℝ
  θ : ℝ

/-- Every parameter, including the treatment rate, is strictly positive. -/
def Params.Positive (p : Params) : Prop :=
  0 < p.ΛH ∧ 0 < p.ΛS ∧ 0 < p.μH ∧ 0 < p.μS ∧ 0 < p.μM ∧ 0 < p.μP ∧
    0 < p.dB ∧ 0 < p.dS ∧ 0 < p.ω ∧ 0 < p.βP ∧ 0 < p.βM ∧ 0 < p.P₀ ∧
    0 < p.M₀ ∧ 0 < p.ε ∧ 0 < p.NE ∧ 0 < p.γ ∧ 0 < p.θ

/-- The cercarial force of infection of humans. -/
noncomputable def lambdaP (p : Params) (P : ℝ) : ℝ :=
  p.βP * P / (p.P₀ + p.ε * P)

/-- The miracidial force of infection of snails. -/
noncomputable def lambdaM (p : Params) (M : ℝ) : ℝ :=
  p.βM * M / (p.M₀ + p.ε * M)

/-- The six equations of the schistosomiasis-only model. -/
noncomputable def field (p : Params) (x : State) : State :=
  ![p.ΛH + p.ω * x 1 - (lambdaP p (x 5) + p.μH) * x 0,
    lambdaP p (x 5) * x 0 - (p.μH + p.ω + p.dB) * x 1,
    p.NE * p.γ * x 1 - p.μM * x 2,
    p.ΛS - (lambdaM p (x 2) + p.μS) * x 3,
    lambdaM p (x 2) * x 3 - (p.μS + p.dS) * x 4,
    p.θ * x 4 - p.μP * x 5]

/-- The disease-free equilibrium in the declared coordinate order. -/
noncomputable def diseaseFree (p : Params) : State :=
  ![p.ΛH / p.μH, 0, 0, p.ΛS / p.μS, 0, 0]

/-- The human factor of the transmission-cycle threshold. -/
noncomputable def RH (p : Params) : ℝ :=
  p.βP * p.NE * p.γ * p.ΛH / (p.μM * p.μH * p.P₀ * (p.μH + p.ω + p.dB))

/-- The snail factor of the transmission-cycle threshold. -/
noncomputable def RS (p : Params) : ℝ :=
  p.βM * p.θ * p.ΛS / (p.μP * p.μS * p.M₀ * (p.μS + p.dS))

/-- The full-cycle threshold `R_B = R_H R_S`. -/
noncomputable def RB (p : Params) : ℝ := RH p * RS p

/-- Nonnegative compartment sizes, including disease-free boundary states. -/
def nonnegative : Set State := {x | ∀ i, 0 ≤ x i}

/-- The closed feasible region: total humans and snails are bounded by recruitment divided
by natural mortality, and larvae by the corresponding maximal host output divided by larval
mortality. -/
noncomputable def feasibleRegion (p : Params) : Set State :=
  {x | x ∈ nonnegative ∧ x 0 + x 1 ≤ p.ΛH / p.μH ∧ x 3 + x 4 ≤ p.ΛS / p.μS ∧
    x 2 ≤ p.NE * p.γ * p.ΛH / (p.μM * p.μH) ∧
    x 5 ≤ p.θ * p.ΛS / (p.μP * p.μS)}

/-- A solution of the specified vector field for all nonnegative times. -/
def ForwardSolution (p : Params) (x : ℝ → State) : Prop :=
  IsIntegralCurveOn x (fun _ => field p) (Set.Ici 0)

/-- Lyapunov stability relative to initial states in `D`. -/
def LyapunovStable (p : Params) (D : Set State) (e : State) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → State, ForwardSolution p x → x 0 ∈ D →
    dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- Lyapunov stability and attraction of every sufficiently close initial state in `D`,
with a forward solution from each such state. -/
def LocallyAsymptoticallyStable (p : Params) (D : Set State) (e : State) : Prop :=
  LyapunovStable p D e ∧
    ∃ δ > 0, ∀ x₀ ∈ D, dist x₀ e < δ →
      (∃ x : ℝ → State, ForwardSolution p x ∧ x 0 = x₀) ∧
      ∀ x : ℝ → State, ForwardSolution p x → x 0 = x₀ → Tendsto x atTop (𝓝 e)

/-- Lyapunov stability and attraction from every initial state in `D`, with forward
solutions that remain in `D`. -/
def GloballyAsymptoticallyStable (p : Params) (D : Set State) (e : State) : Prop :=
  LyapunovStable p D e ∧
    (∀ x₀ ∈ D, ∃ x : ℝ → State, ForwardSolution p x ∧ x 0 = x₀ ∧
      ∀ t, 0 ≤ t → x t ∈ D) ∧
    ∀ x : ℝ → State, ForwardSolution p x → x 0 ∈ D → Tendsto x atTop (𝓝 e)

/-- **Human–snail schistosomiasis threshold.** For strictly positive parameters, the
disease-free state is an equilibrium. It is locally asymptotically stable relative to the
nonnegative orthant when `R_B < 1`, and is Lyapunov unstable there when `R_B > 1`. For `R_B < 1`
it is globally asymptotically stable on the closed feasible region, including its boundary.
Here the feasible region is explicitly the population and larval-output bounds in
`feasibleRegion`; forward existence and invariance are included in global stability.
Varying only the treatment rate gives elasticity `-ω / (μ_H + ω + d_B) < 0`.

Source: S. Mushayabasa and C. P. Bhunu, "Modeling schistosomiasis and HIV/AIDS codynamics",
Computational and Mathematical Methods in Medicine (2011), article 846174, Section 3.2,
Equations (24)–(29), (31), Theorems 3–5, https://doi.org/10.1155/2011/846174. -/
theorem_wanted diseaseFree_threshold (p : Params) (hp : p.Positive) :
    field p (diseaseFree p) = 0 ∧
    (RB p < 1 → LocallyAsymptoticallyStable p nonnegative (diseaseFree p)) ∧
    (1 < RB p → ¬ LyapunovStable p nonnegative (diseaseFree p)) ∧
    (RB p < 1 → GloballyAsymptoticallyStable p (feasibleRegion p) (diseaseFree p)) ∧
    HasDerivAt (fun ω : ℝ => RB {p with ω := ω})
      (-(RB p) / (p.μH + p.ω + p.dB)) p.ω ∧
    p.ω / RB p * deriv (fun ω : ℝ => RB {p with ω := ω}) p.ω =
      -(p.ω / (p.μH + p.ω + p.dB)) ∧
    -(p.ω / (p.μH + p.ω + p.dB)) < 0

end WantedExt.Biology.SchistosomiasisThresholdWanted
