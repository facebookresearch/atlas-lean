/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Global stability of the NSFD delayed HIV model with CTL response

The three threshold regimes of Vaz and Torres (2022), Section 3, Theorems 4–6.
-/

@[expose] public section

namespace WantedExt.Biology.DelayedHIVCTLGlobalStabilityWanted

open Filter Topology

noncomputable section

/-- The compartments `(X, Y, V, Z)`: uninfected cells, infected cells, virus and CTLs. -/
abbrev State := Fin 4 → ℝ

/-- Parameters of the delayed HIV model with CTL response, nine real numbers: recruitment
rate `λ` (`lambda`), uninfected-cell death rate `d`, infection rate `β` (`beta`), infected-cell
death rate `a`, CTL killing rate `p`, viral burst size `N` (`burst`), viral clearance rate `μ`
(`mu`), CTL proliferation rate `c` and CTL death rate `s`. -/
structure Params where
  /-- Recruitment rate `λ`. -/
  lambda : ℝ
  /-- Uninfected-cell death rate. -/
  d : ℝ
  /-- Infection rate `β`. -/
  beta : ℝ
  /-- Infected-cell death rate. -/
  a : ℝ
  /-- CTL killing rate. -/
  p : ℝ
  /-- Viral burst size `N`. -/
  burst : ℝ
  /-- Viral clearance rate `μ`. -/
  mu : ℝ
  /-- CTL proliferation rate. -/
  c : ℝ
  /-- CTL death rate. -/
  s : ℝ

/-- All model parameters are strictly positive. -/
def Params.Positive (P : Params) : Prop :=
  0 < P.lambda ∧ 0 < P.d ∧ 0 < P.beta ∧ 0 < P.a ∧ 0 < P.p ∧
    0 < P.burst ∧ 0 < P.mu ∧ 0 < P.c ∧ 0 < P.s

/-- The basic reproduction number `β N λ / (d μ)`. -/
def Params.R0 (P : Params) : ℝ :=
  P.beta * P.burst * P.lambda / (P.d * P.mu)

/-- The immune-response threshold `β N (λ c μ - β s a N) / (d c μ²)`. -/
def Params.R1 (P : Params) : ℝ :=
  P.beta * P.burst * (P.lambda * P.c * P.mu - P.beta * P.s * P.a * P.burst) /
    (P.d * P.c * P.mu ^ 2)

/-- The infection-free equilibrium `(λ / d, 0, 0, 0)`. -/
def Params.infectionFree (P : Params) : State :=
  ![P.lambda / P.d, 0, 0, 0]

/-- The immune-free infected equilibrium
`(μ / (β N), (β N λ - d μ) / (β N a), (β N λ - d μ) / (β μ), 0)`, biologically admissible when
`R₀ > 1`. -/
def Params.immuneFree (P : Params) : State :=
  ![P.mu / (P.beta * P.burst),
    (P.beta * P.burst * P.lambda - P.d * P.mu) / (P.beta * P.burst * P.a),
    (P.beta * P.burst * P.lambda - P.d * P.mu) / (P.beta * P.mu), 0]

/-- The CTL-active equilibrium `(X, Y, a N Y / μ, a (R₁ - 1) / p)`, where
`X = (λ c μ - β s a N) / (d c μ)` and `Y = s / (c X)`, used only when `R₁ > 1`. -/
def Params.ctlActive (P : Params) : State :=
  let X := (P.lambda * P.c * P.mu - P.beta * P.s * P.a * P.burst) /
    (P.d * P.c * P.mu)
  let Y := P.s / (P.c * X)
  ![X, Y, P.a * P.burst * Y / P.mu, P.a * (P.R1 - 1) / P.p]

/-- The stationary equations at `e = (X, Y, V, Z)`: `λ - d X - β X V = 0`,
`β X V - a Y - p Y Z = 0`, `a N Y - μ V = 0` and `c X Y Z - s Z = 0`, shared by the continuous
model and its NSFD scheme. -/
def IsEquilibrium (P : Params) (e : State) : Prop :=
  P.lambda - P.d * e 0 - P.beta * e 0 * e 2 = 0 ∧
    P.beta * e 0 * e 2 - P.a * e 1 - P.p * e 1 * e 3 = 0 ∧
    P.a * P.burst * e 1 - P.mu * e 2 = 0 ∧
    P.c * e 0 * e 1 * e 3 - P.s * e 3 = 0

/-- The NSFD scheme of Vaz and Torres (their equations (3)) for every `n ≥ 0`, with step `φ`
and delay `τ = m φ`, writing `u k = (X_k, Y_k, V_k, Z_k)`:
`(X_{n+1} - X_n) / φ = λ - d X_{n+1} - β X_{n+1} V_n`,
`(Y_{n+1} - Y_n) / φ = β X_{n-m+1} V_{n-m} - a Y_{n+1} - p Y_{n+1} Z_n`,
`(V_{n+1} - V_n) / φ = a N Y_{n+1} - μ V_{n+1}` and
`(Z_{n+1} - Z_n) / φ = c X_n Y_{n+1} Z_n - s Z_{n+1}`.
Integer indices retain the initial history; when `m = 0`, the infection term uses `X_{n+1}`. -/
def IsSolution (P : Params) (φ : ℝ) (m : ℕ) (u : ℤ → State) : Prop :=
  ∀ n : ℕ,
    (u ((n : ℤ) + 1) 0 - u n 0) / φ =
      P.lambda - P.d * u ((n : ℤ) + 1) 0 - P.beta * u ((n : ℤ) + 1) 0 * u n 2 ∧
    (u ((n : ℤ) + 1) 1 - u n 1) / φ =
      P.beta * u ((n : ℤ) - m + 1) 0 * u ((n : ℤ) - m) 2 -
        P.a * u ((n : ℤ) + 1) 1 - P.p * u ((n : ℤ) + 1) 1 * u n 3 ∧
    (u ((n : ℤ) + 1) 2 - u n 2) / φ =
      P.a * P.burst * u ((n : ℤ) + 1) 1 - P.mu * u ((n : ℤ) + 1) 2 ∧
    (u ((n : ℤ) + 1) 3 - u n 3) / φ =
      P.c * u n 0 * u ((n : ℤ) + 1) 1 * u n 3 - P.s * u ((n : ℤ) + 1) 3

/-- The full delay window `(u_n, u_{n-1}, …, u_{n-m})`. -/
def history (m : ℕ) (u : ℤ → State) (n : ℤ) : Fin (m + 1) → State :=
  fun j => u (n - (j.val : ℤ))

/-- Initial conditions (4): nonnegative on `{-m, …, 0}`, strictly positive at zero. -/
def AdmissibleHistory (m : ℕ) (u : ℤ → State) : Prop :=
  (∀ j : Fin (m + 1), ∀ i : Fin 4, 0 ≤ history m u 0 j i) ∧
    ∀ i : Fin 4, 0 < u 0 i

/-- An equilibrium is Lyapunov stable relative to admissible histories and attracts every
solution with such a history. Both distance and convergence use the entire delay window,
with its finite-product supremum metric. -/
def GloballyAsymptoticallyStable (P : Params) (φ : ℝ) (m : ℕ) (e : State) : Prop :=
  IsEquilibrium P e ∧
    (∀ ε > 0, ∃ δ > 0, ∀ u : ℤ → State,
      IsSolution P φ m u → AdmissibleHistory m u →
      dist (history m u 0) (fun _ => e) < δ →
      ∀ n : ℕ, dist (history m u n) (fun _ => e) < ε) ∧
    ∀ u : ℤ → State, IsSolution P φ m u → AdmissibleHistory m u →
      Tendsto (fun n : ℕ => history m u n) atTop (𝓝 (fun _ => e))

/-- Global stability of the NSFD-discretized delayed HIV model with CTL response.
For all positive parameters, every step `φ > 0` and every delay `τ = m φ`, including `m = 0`,
the infection-free equilibrium is globally asymptotically stable if `R₀ ≤ 1`, the immune-free
infected equilibrium if `R₁ ≤ 1 < R₀`, and the CTL-active equilibrium if `R₁ > 1`.
The basin consists of nonnegative initial histories with all four coordinates positive at zero;
stability and attraction concern the full delay history. Both threshold equalities are included,
and the immune-free case imposes no lower bound on `R₁`.

Source: Sandra Vaz and Delfim F. M. Torres, "Discrete-Time System of an Intracellular Delayed
HIV Model with CTL Immune Response", Springer Proceedings in Mathematics & Statistics (2022),
211–229, https://doi.org/10.1007/978-3-031-17558-9_12; arXiv:2205.02199, Section 3,
equations (3)–(4) and Theorems 4–6, https://doi.org/10.48550/arXiv.2205.02199. -/
theorem_wanted nsfd_globallyAsymptoticallyStable (P : Params) (hP : P.Positive)
    (φ : ℝ) (hφ : 0 < φ) (m : ℕ) :
    (P.R0 ≤ 1 → GloballyAsymptoticallyStable P φ m P.infectionFree) ∧
    (P.R1 ≤ 1 → 1 < P.R0 → GloballyAsymptoticallyStable P φ m P.immuneFree) ∧
    (1 < P.R1 → GloballyAsymptoticallyStable P φ m P.ctlActive)

end

end WantedExt.Biology.DelayedHIVCTLGlobalStabilityWanted
