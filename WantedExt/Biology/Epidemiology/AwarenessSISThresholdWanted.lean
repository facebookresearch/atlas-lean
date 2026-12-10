/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Epidemic threshold of SIS with contact, local and global awareness

An SIS infection spreads on an uncorrelated network with degree distribution `P` over the
degrees `1, …, n`, mean degree `⟨k⟩` and recovery rate `γ = 1`. Along an edge from an
infectious node `j` to a susceptible node `i` the infection rate is `q_ij = A_i T_j` with
transmission rate `T_j = λ` and admission rate
`A_i = ψ(k_i) (1 - α k_i^inf / k_i) (1 - β ρ(t))`, where `ψ` is a positive non-increasing
function of the degree (contact awareness), `k_i^inf` the number of infected neighbours of
`i`, `α ∈ [0, 1]` the strength of local awareness, `ρ(t)` the overall prevalence and
`β ∈ [0, 1]` the strength of global awareness. With `ρ_k` the prevalence among degree-`k`
nodes and `Θ = ∑_k k P(k) ρ_k / ⟨k⟩` the probability that a random edge points to an
infected node, the heterogeneous mean-field equations are

`dρ_k/dt = -ρ_k + λ k ψ(k) (1 - ρ_k) Θ (1 - αΘ) (1 - βρ)
  - λα ψ(k) (1 - ρ_k) (1 - βρ) Θ (1 - Θ)`,

with `ρ = ∑_k P(k) ρ_k`.

With `⟨k²ψ(k)⟩ > α⟨kψ(k)⟩`, the infection-free equilibrium `ρ ≡ 0` is locally
asymptotically stable if `λ < λc` and unstable if `λ > λc`, where
`λc = ⟨k⟩ / (⟨k²ψ(k)⟩ - α⟨kψ(k)⟩)`. In particular `λc` does not depend on the global
awareness `β`, is strictly increasing in the local awareness `α` on its domain in `[0, 1]`,
and for `α = 0`, `ψ ≡ 1` reduces to the classical threshold `λc = ⟨k⟩ / ⟨k²⟩`.

The degree distribution `P`, the nonemptiness of the degree range and `λ ≥ 0` are the
source's standing assumptions; the critical case `λ = λc` is not covered, as in the source.

Sources: Q. Wu, X. Fu, M. Small, X.-J. Xu, "The impact of awareness on epidemic spreading
in networks", Chaos 22 (2012) 013101, Section II (admission rate, Eq. 2; mean-field
equations, Eq. 9) and Section III (Lemma 1, Jacobian `J₀`, threshold Eq. 11),
https://doi.org/10.1063/1.3673573.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted

open Filter Topology

/-- Mean degree `⟨k⟩ = ∑_k k P(k)` over the degrees `k = 1, …, n` (the degree class
`k : Fin n` has degree `k + 1`). -/
noncomputable def meanDegree (n : ℕ) (P : Fin n → ℝ) : ℝ :=
  ∑ k, P k * ((k.val : ℝ) + 1)

/-- Overall prevalence `ρ = ∑ k, P k * ρ k`. -/
noncomputable def prevalence (n : ℕ) (P : Fin n → ℝ) (ρ : Fin n → ℝ) : ℝ :=
  ∑ k, P k * ρ k

/-- Edge-weighted prevalence `Θ = (∑_k k P(k) ρ_k) / ⟨k⟩` over the degrees `k = 1, …, n`
(the degree class `k : Fin n` has degree `k + 1`). -/
noncomputable def edgePrevalence (n : ℕ) (P : Fin n → ℝ) (ρ : Fin n → ℝ) : ℝ :=
  (∑ k, ((k.val : ℝ) + 1) * P k * ρ k) / meanDegree n P

/-- The heterogeneous mean-field vector field (Eq. 9 of the source, with `γ = 1`):
`-ρ_k + λ k ψ(k) (1 - ρ_k) Θ (1 - αΘ) (1 - βρ)
- λα ψ(k) (1 - ρ_k) (1 - βρ) Θ (1 - Θ)`. -/
noncomputable def awarenessField (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β lam : ℝ)
    (ρ : Fin n → ℝ) : Fin n → ℝ := fun k =>
  let Θ := edgePrevalence n P ρ
  let ρbar := prevalence n P ρ
  let deg : ℝ := (k.val : ℝ) + 1
  (-ρ k) + lam * deg * ψ (k.val + 1) * (1 - ρ k) * Θ * (1 - α * Θ) * (1 - β * ρbar)
    - lam * α * ψ (k.val + 1) * (1 - ρ k) * (1 - β * ρbar) * Θ * (1 - Θ)

/-- The moment `⟨k²ψ(k)⟩ = ∑_k P(k) k² ψ(k)` over the degrees `k = 1, …, n`
(the degree class `k : Fin n` has degree `k + 1`). -/
noncomputable def degSqPsiMoment (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k, P k * ((k.val : ℝ) + 1) ^ 2 * ψ (k.val + 1)

/-- The moment `⟨kψ(k)⟩ = ∑_k P(k) k ψ(k)` over the degrees `k = 1, …, n`
(the degree class `k : Fin n` has degree `k + 1`). -/
noncomputable def degPsiMoment (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) : ℝ :=
  ∑ k, P k * ((k.val : ℝ) + 1) * ψ (k.val + 1)

/-- The epidemic threshold `λc = ⟨k⟩ / (⟨k²ψ(k)⟩ - α⟨kψ(k)⟩)` (Eq. 11 of the source). -/
noncomputable def threshold (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α : ℝ) : ℝ :=
  meanDegree n P / (degSqPsiMoment n P ψ - α * degPsiMoment n P ψ)

/-- The state space `[0, 1]ⁿ` of degree-class prevalences. -/
def stateSpace (n : ℕ) : Set (Fin n → ℝ) := {ρ | ∀ k, ρ k ∈ Set.Icc (0 : ℝ) 1}

/-- Model hypotheses: `n ≥ 1` degree classes `1, …, n`; `P` a degree distribution; `ψ` a
positive non-increasing function of the degree; awareness strengths in `[0, 1]`. -/
structure AwarenessSIS (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ) (α β : ℝ) : Prop where
  n_pos : 0 < n
  P_nonneg : ∀ k, 0 ≤ P k
  P_sum : ∑ k, P k = 1
  psi_pos : ∀ k, 0 < ψ k
  psi_antitone : Antitone ψ
  alpha_mem : α ∈ Set.Icc (0 : ℝ) 1
  beta_mem : β ∈ Set.Icc (0 : ℝ) 1

/-- Lyapunov stability of `e` for the solutions of `x' = F x` on `[0, ∞)` staying in `D`: for
every `ε > 0` there is `δ > 0` such that every such solution with `‖x(0) - e‖ < δ` has
`‖x(t) - e‖ < ε` for all `t ≥ 0`. -/
def LyapunovStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (D : Set V) (e : V) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → V, IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) →
    (∀ t, 0 ≤ t → x t ∈ D) → dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- Local asymptotic stability of `e`: Lyapunov stability, and some `δ > 0` such that every
solution of `x' = F x` on `[0, ∞)` staying in `D` with `‖x(0) - e‖ < δ` tends to `e` as
`t → ∞`. -/
def LocallyAsymptoticallyStable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (D : Set V) (e : V) : Prop :=
  LyapunovStable F D e ∧ ∃ δ > 0, ∀ x : ℝ → V,
    IsIntegralCurveOn x (fun _ => F) (Set.Ici 0) → (∀ t, 0 ≤ t → x t ∈ D) →
    dist (x 0) e < δ → Tendsto x atTop (𝓝 e)

/-- Instability of `e`: failure of Lyapunov stability for the solutions staying in `D`. -/
def Unstable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : V → V) (D : Set V) (e : V) : Prop :=
  ¬LyapunovStable F D e

/-- **Epidemic threshold of SIS with contact, local and global awareness.** Theorem of Wu,
Fu, Small and Xu (2012), threshold Eq. 11: with `⟨k²ψ(k)⟩ > α⟨kψ(k)⟩` (`hpos`) and
`0 ≤ λ` (`hlam`), `ρ ≡ 0` is an equilibrium of the mean-field equations (Eq. 9); it is
locally asymptotically stable in `[0, 1]ⁿ` if `λ < λc` and unstable if `λ > λc`; `λc`
is strictly increasing in `α` on its domain in `[0, 1]`; for `α = 0`, `ψ ≡ 1` it is the
classical threshold `⟨k⟩ / ⟨k²⟩`. Stability and instability concern the solutions that stay
in `[0, 1]ⁿ`.

Source: Wu, Fu, Small and Xu (2012), Sections II–III. -/
theorem_wanted epidemic_threshold (n : ℕ) (P : Fin n → ℝ) (ψ : ℕ → ℝ)
    (α β lam : ℝ) (hmodel : AwarenessSIS n P ψ α β) (hlam : 0 ≤ lam)
    (hpos : α * degPsiMoment n P ψ < degSqPsiMoment n P ψ) :
    awarenessField n P ψ α β lam 0 = 0 ∧
    (lam < threshold n P ψ α →
      LocallyAsymptoticallyStable (awarenessField n P ψ α β lam) (stateSpace n) 0) ∧
    (threshold n P ψ α < lam →
      Unstable (awarenessField n P ψ α β lam) (stateSpace n) 0) ∧
    StrictMonoOn (threshold n P ψ)
      {α | α ∈ Set.Icc (0 : ℝ) 1 ∧ α * degPsiMoment n P ψ < degSqPsiMoment n P ψ} ∧
    threshold n P (fun _ => 1) 0
      = meanDegree n P / (∑ k, P k * ((k.val : ℝ) + 1) ^ 2)

end WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted
