/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Absolute asymptotic stability of a switched linear system

A finite family `A : Fin m → Matrix (Fin n) (Fin n) ℝ` and a switching signal `σ : ℕ → Fin m`
define the trajectory `x (k + 1) = A (σ k) *ᵥ x k` from an initial vector `x 0`. The family is
absolutely asymptotically stable when every trajectory, for every initial vector and every
switching signal, tends to `0`.
-/

@[expose] public section

open Filter Topology

namespace Matrix

variable {m n : ℕ}

/-- The trajectory of the switched linear system `x (k + 1) = A (σ k) *ᵥ x k` with initial vector
`x₀`, for a family `A` of real `n × n` matrices indexed by `Fin m` and a switching signal
`σ : ℕ → Fin m`. -/
def switchedTrajectory (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → Fin m)
    (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => A (σ k) *ᵥ switchedTrajectory A σ x₀ k

@[simp]
theorem switchedTrajectory_zero (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → Fin m)
    (x₀ : Fin n → ℝ) : switchedTrajectory A σ x₀ 0 = x₀ :=
  rfl

@[simp]
theorem switchedTrajectory_succ (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (σ : ℕ → Fin m)
    (x₀ : Fin n → ℝ) (k : ℕ) :
    switchedTrajectory A σ x₀ (k + 1) = A (σ k) *ᵥ switchedTrajectory A σ x₀ k :=
  rfl

/-- **Absolute asymptotic stability under arbitrary switching.** A family `A : Fin m → Matrix
(Fin n) (Fin n) ℝ` of real `n × n` matrices is absolutely asymptotically stable if, for every
switching signal `σ : ℕ → Fin m` and every initial vector `x₀ : Fin n → ℝ`, the trajectory
`x 0 = x₀`, `x (k + 1) = A (σ k) *ᵥ x k` tends to `0` (in the product topology on `Fin n → ℝ`).
The source fixes positive `m` and `n`; the definition also makes sense, trivially, when `m = 0`
(no switching signals) or `n = 0`.

Source: [A. A. Ahmadi and R. M. Jungers, *Lower bounds on complexity of Lyapunov functions for
switched linear systems* (§1, equation (1) and the following paragraph, p. 2)]
[ahmadi2016lyapunov]. -/
def IsAbsolutelyAsymptoticallyStable (A : Fin m → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ (σ : ℕ → Fin m) (x₀ : Fin n → ℝ), Tendsto (switchedTrajectory A σ x₀) atTop (𝓝 0)

end Matrix
