/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.LSVIUCB

/-!
# LSVI-UCB specification

The backward ridge-regression sweep, greedy interaction and computational cost, using the
existing LSVI-UCB model.
-/

open Matrix Finset
open scoped InnerProductSpace

namespace Cslib.MachineLearning.LSVIUCB

open Cslib.MachineLearning.LeastSquares Cslib.MachineLearning.RecursiveLeastSquares

/-- **LSVI-UCB procedure and computational cost.** With positive regularization and
nonnegative episode bonuses, the backward sweep uses all earlier transitions and the current
episode's next-stage values at the observed successor state. It fits the ridge estimate, adds
the elliptical bonus, caps only above at the horizon, and permits any greedy action. Initial
states and realized environment transitions are arbitrary. Episodes and stages are numbered
from zero; stage `H` is terminal. A constant bonus is a constant sequence.

The values depend only on past data and are evaluated from the stored weights and inverse
Gram matrices; they need not be linear in the features. For positive feature dimension,
Sherman–Morrison execution uses at most `25 d² A K` operations per step and
`1 + 25 d² A K (K H)` overall, and at most `3 (d² H + d A (K H))` stored cells.
These count arithmetic operations, comparisons and feature evaluations in `TimeM` and cells
of the returned `Store`; receipt of states/rewards and bookkeeping are free, and transient
workspace is excluded. No finiteness assumption on the state space is needed.

Source: Jin, Yang, Wang and Jordan, *Provably Efficient Reinforcement Learning with Linear
Function Approximation*, COLT 2020, PMLR 125, arXiv:1907.05388v2, Algorithm 1 and the discussion
after Theorem 3.1; Mathematics of Operations Research 48(3):1496–1521 (2023),
doi:10.1287/moor.2022.1309. -/
public theorem_wanted lsviUCB_spec {S : Type*} {A ι : Type}
    [Fintype A] [Nonempty A] [Fintype ι] [DecidableEq ι] {H : ℕ}
    (φ : S × A → EuclideanSpace ℝ ι) (r : Fin H → S × A → ℝ)
    (lam : ℝ) (β : ℕ → ℝ) (hlam : 0 < lam) (hβ : ∀ k, 0 ≤ β k)
    (ω : ℕ → ℕ → S × A) (K : ℕ) :
    (∀ k, qValue φ r lam β ω k H = 0) ∧
    (∀ k (h : Fin H),
      gramMatrix φ lam ω k h = lam • 1 +
        ∑ τ ∈ range k, vecMulVec (φ (ω τ h)).ofLp (φ (ω τ h)).ofLp ∧
      (∀ τ, target φ r lam β ω k h τ = r h (ω τ h) +
        ⨆ b : A, qValue φ r lam β ω k ((h : ℕ) + 1) ((ω τ ((h : ℕ) + 1)).1, b)) ∧
      weight φ r lam β ω k h = (gramMatrix φ lam ω k h)⁻¹ *ᵥ
        ∑ τ ∈ range k, target φ r lam β ω k h τ • (φ (ω τ h)).ofLp ∧
      ∀ z, qValue φ r lam β ω k h z =
        min (weight φ r lam β ω k h ⬝ᵥ (φ z).ofLp +
          β k * √((φ z).ofLp ⬝ᵥ ((gramMatrix φ lam ω k h)⁻¹ *ᵥ (φ z).ofLp))) H) ∧
    (∀ h : Fin H, gramMatrix φ lam ω 0 h = lam • 1 ∧ weight φ r lam β ω 0 h = 0) ∧
    (∀ k (h : Fin H),
      let X := designMatrix (fun τ => (φ (ω τ h)).ofLp) k
      let y := fun τ : Fin k => target φ r lam β ω k h τ
      weight φ r lam β ω k h = ridgeEstimate X y lam ∧
      (∀ w, ridge X y lam w =
        ∑ τ ∈ range k, (target φ r lam β ω k h τ - w ⬝ᵥ (φ (ω τ h)).ofLp) ^ 2 +
          lam * (w ⬝ᵥ w)) ∧
      (∀ w, ridge X y lam (weight φ r lam β ω k h) ≤ ridge X y lam w) ∧
      ∀ w, ridge X y lam w ≤ ridge X y lam (weight φ r lam β ω k h) →
        w = weight φ r lam β ω k h) ∧
    (∀ k (ω' : ℕ → ℕ → S × A), (∀ τ < k, ω' τ = ω τ) →
      qValue φ r lam β ω' k = qValue φ r lam β ω k) ∧
    (0 < β 0 → ∀ (h : Fin H) (z z' : S × A), φ z ≠ 0 → φ z' = -φ z →
      ¬ ∃ θ : EuclideanSpace ℝ ι, ∀ z'', qValue φ r lam β ω 0 h z'' = ⟪φ z'', θ⟫_ℝ) ∧
    (IsRun φ r lam β ω K ↔ ∀ k < K, ∀ h < H, ∀ b : A,
      qValue φ r lam β ω k h ((ω k h).1, b) ≤ qValue φ r lam β ω k h (ω k h)) ∧
    (∀ (init : ℕ → S) (env : ℕ → ℕ → S × A → S),
      let ρ := run φ r lam β init env
      IsRun φ r lam β ρ K ∧ (∀ k, (ρ k 0).1 = init k) ∧
      (∀ k h, (ρ k (h + 1)).1 = env k h (ρ k h)) ∧
      ∀ k < K, ∀ h : Fin H, (runT φ r lam β ρ K).ret.2 k h = (ρ k h).2) ∧
    (∀ h : Fin H, (runT φ r lam β ω K).ret.1.invs h = (gramMatrix φ lam ω K h)⁻¹) ∧
    (0 < K → ∀ h : Fin H,
      (runT φ r lam β ω K).ret.1.weights h = weight φ r lam β ω (K - 1) h) ∧
    (∀ τ < K, ∀ h < H, ∀ b,
      (runT φ r lam β ω K).ret.1.feat τ h b = (φ ((ω τ h).1, b)).ofLp) ∧
    (∀ τ < K, ∀ h < H, (runT φ r lam β ω K).ret.1.act τ h = (ω τ h).2) ∧
    (∀ τ < K, ∀ h : Fin H, (runT φ r lam β ω K).ret.1.rew τ h = r h (ω τ h)) ∧
    (runT φ r lam β ω K).ret.1.records.length = K ∧
    (runT φ r lam β ω K).ret.1.cells = H * Fintype.card ι ^ 2 + H * Fintype.card ι +
      K * H * (Fintype.card A * Fintype.card ι + 2) ∧
    (runT φ r lam β ω K).time =
      1 + ∑ k ∈ range K, ∑ h ∈ range H, stepCost (Fintype.card ι) (Fintype.card A) H k h ∧
    (1 ≤ Fintype.card ι →
      (∀ k < K, ∀ h < H, stepCost (Fintype.card ι) (Fintype.card A) H k h ≤
        25 * Fintype.card ι ^ 2 * Fintype.card A * K) ∧
      (runT φ r lam β ω K).time ≤
        1 + 25 * Fintype.card ι ^ 2 * Fintype.card A * K * (K * H) ∧
      (runT φ r lam β ω K).ret.1.cells ≤
        3 * (Fintype.card ι ^ 2 * H + Fintype.card ι * Fintype.card A * (K * H)))

end Cslib.MachineLearning.LSVIUCB
