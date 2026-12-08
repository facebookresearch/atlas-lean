/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Order.LeftRight

@[expose] public section

namespace WantedExt.Biology.ImpulsiveGoodwinAffineFeedbackWanted

open Filter Topology

/-- Clearance and transfer rates, local feedback gain, and basal tropic-hormone production. -/
structure Params where
  b₁ : ℝ
  b₂ : ℝ
  b₃ : ℝ
  g₁ : ℝ
  g₂ : ℝ
  k : ℝ
  μ : ℝ
  b₁_pos : 0 < b₁
  b₂_pos : 0 < b₂
  b₃_pos : 0 < b₃
  g₁_pos : 0 < g₁
  g₂_pos : 0 < g₂
  k_nonneg : 0 ≤ k
  μ_nonneg : 0 ≤ μ

/-- Globally bounded frequency and amplitude modulation; all bounds are finite real numbers. -/
structure Modulation where
  Φ : ℝ → ℝ
  Ψ : ℝ → ℝ
  Φ₁ : ℝ
  Φ₂ : ℝ
  Ψ₁ : ℝ
  Ψ₂ : ℝ
  Φ_monotone : Monotone Φ
  Ψ_antitone : Antitone Ψ
  Φ₁_pos : 0 < Φ₁
  Φ_lt : Φ₁ < Φ₂
  Ψ₁_pos : 0 < Ψ₁
  Ψ_lt : Ψ₁ < Ψ₂
  Φ_bounds : ∀ u : ℝ, Φ₁ ≤ Φ u ∧ Φ u ≤ Φ₂
  Ψ_bounds : ∀ u : ℝ, Ψ₁ ≤ Ψ u ∧ Ψ u ≤ Ψ₂

/-- The matrix `A_k` of the dynamics between pulses in coordinates `(R, L, T)`, with rows
`(-b₁, 0, 0)`, `(g₁, -b₂, -k)` and `(0, g₂, -b₃)`. -/
noncomputable def A (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-p.b₁, 0, 0; p.g₁, -p.b₂, -p.k; 0, p.g₂, -p.b₃]

/-- Pulses enter the release-hormone coordinate. -/
noncomputable def B : Fin 3 → ℝ := ![1, 0, 0]

/-- The measured output is the effector-hormone concentration. -/
noncomputable def C : Fin 3 → ℝ := ![0, 0, 1]

/-- Basal production enters the tropic-hormone coordinate. -/
noncomputable def D : Fin 3 → ℝ := ![0, 1, 0]

/-- Pulse timing and amplitudes use the pre-pulse effector level. Left continuity is imposed
on the physical time domain `[0, ∞)`, so the value at time zero is the initial pre-pulse state. -/
def PulseConditions (m : Modulation) (x : ℝ → Fin 3 → ℝ) (t amplitude : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧
    (∀ n : ℕ, amplitude n = m.Ψ (x (t n) 2) ∧ t (n + 1) = t n + m.Φ (x (t n) 2)) ∧
    ∀ s : ℝ, 0 ≤ s → ContinuousWithinAt x (Set.Icc 0 s) s

/-- A left-continuous solution with state coordinates `(R, L, T)`, componentwise affine
flow between successive firing times, and a release-only jump specified by its right limit. -/
def IsSolution (p : Params) (m : Modulation) (x : ℝ → Fin 3 → ℝ)
    (t amplitude : ℕ → ℝ) : Prop :=
  PulseConditions m x t amplitude ∧
    (∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (t n) (t (n + 1)) →
      HasDerivAt (fun u => x u 0) (-p.b₁ * x s 0) s ∧
      HasDerivAt (fun u => x u 1)
        (p.g₁ * x s 0 - p.b₂ * x s 1 - p.k * x s 2 + p.μ) s ∧
      HasDerivAt (fun u => x u 2) (p.g₂ * x s 1 - p.b₃ * x s 2) s) ∧
    ∀ n : ℕ, Tendsto x (𝓝[>] (t n))
      (𝓝 (![x (t n) 0 + amplitude n, x (t n) 1, x (t n) 2]))

/-- The impulsive Goodwin oscillator with local affine feedback has positive clearance and
transfer rates, nonnegative gain `k` and basal level `μ`, monotone bounded frequency modulation
`Φ`, and antitone bounded amplitude modulation `Ψ`. Its left-continuous component equations
and pre-pulse firing law are equivalent to `x' = A x + μ • D` between pulses and
`x(tₙ⁺) = x(tₙ) + λₙ • B`. The output `C x` is testosterone. Setting `k = μ = 0`
recovers the continuous equations of the impulsive Goodwin oscillator, with the same pulse law.
Solutions are represented on nonnegative time; no continuity of the modulation functions or
forward invariance of the positive octant is imposed.

Source: H. Taghvafard, A. Medvedev, A. V. Proskurnikov and M. Cao,
"Impulsive model of endocrine regulation with a local continuous feedback",
Mathematical Biosciences 310 (2019), 128–135, https://doi.org/10.1016/j.mbs.2019.02.006.
Accepted-manuscript numbering: Section 2.1, Equations (1)–(5), including the bounds (4). -/
public theorem_wanted isSolution_iff_matrix (p : Params) (m : Modulation)
    (x : ℝ → Fin 3 → ℝ) (t amplitude : ℕ → ℝ) :
    (IsSolution p m x t amplitude ↔
      PulseConditions m x t amplitude ∧
        (∀ (n : ℕ) (s : ℝ), s ∈ Set.Ioo (t n) (t (n + 1)) →
          HasDerivAt x ((A p).mulVec (x s) + p.μ • D) s) ∧
        ∀ n : ℕ, Tendsto x (𝓝[>] (t n)) (𝓝 (x (t n) + amplitude n • B))) ∧
      (∀ z : Fin 3 → ℝ, dotProduct C z = z 2) ∧
      (p.k = 0 → p.μ = 0 → ∀ z : Fin 3 → ℝ,
        (A p).mulVec z + p.μ • D =
          ![-p.b₁ * z 0, p.g₁ * z 0 - p.b₂ * z 1, p.g₂ * z 1 - p.b₃ * z 2])

end WantedExt.Biology.ImpulsiveGoodwinAffineFeedbackWanted
