/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Global threshold dynamics of the competition-consistent delayed logistic equation

Recruitment accounts for mortality and competition with the whole population throughout
maturation. Stability is measured by uniform perturbations of the complete initial history.

Source: C.-J. Lin, T.-H. Hsu and G. S. K. Wolkowicz, "Population Growth and Competition Models
with Decay and Competition Consistent Delay" (2021), Sections 2–3,
https://doi.org/10.48550/arXiv.2106.08205.
-/

@[expose] public section

namespace WantedExt.Biology.CompetitionConsistentDelayedLogisticWanted

open Set Filter
open scoped Topology

/-- The basic reproduction number `γ exp (-μ τ) / μ`. -/
noncomputable def reproductionNumber (γ μ τ : ℝ) : ℝ :=
  γ * Real.exp (-μ * τ) / μ

/-- The extinction delay `log (γ / μ) / μ`; it is positive precisely when `γ > μ`
for positive birth and death rates. -/
noncomputable def extinctionDelay (γ μ : ℝ) : ℝ :=
  Real.log (γ / μ) / μ

/-- Continuous nonnegative initial data on the entire history interval. -/
def NonnegativeHistory (τ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Icc (-τ) 0) ∧ ∀ s ∈ Icc (-τ) 0, 0 ≤ φ s

/-- Continuous strictly positive initial data on the entire history interval. -/
def PositiveHistory (τ : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Icc (-τ) 0) ∧ ∀ s ∈ Icc (-τ) 0, 0 < φ s

/-- A global solution with history `φ`, continuous on `[-τ, ∞)`, with the prescribed
right derivative at every nonnegative time. Continuity makes every recruitment integral
integrable when `τ > 0`. -/
structure IsSolution (γ μ κ τ : ℝ) (φ x : ℝ → ℝ) : Prop where
  eqOn_history : EqOn x φ (Icc (-τ) 0)
  continuousOn : ContinuousOn x (Ici (-τ))
  hasDerivWithinAt : ∀ t, 0 ≤ t →
    HasDerivWithinAt x
      (γ * x (t - τ) * Real.exp (-μ * τ - κ * ∫ v in (t - τ)..t, x v) -
        μ * x t - κ * (x t) ^ 2) (Ici t) t

/-- A positive constant equilibrium, characterized by the recruitment-balance equation. -/
def IsPositiveEquilibrium (γ μ κ τ c : ℝ) : Prop :=
  0 < c ∧ γ * Real.exp (-μ * τ - κ * τ * c) = μ + κ * c

/-- Global asymptotic stability relative to a class of histories: Lyapunov stability
under uniform history perturbations, together with attraction of every global solution
from that class. The future bound also covers the initial history. -/
def GloballyAsymptoticallyStable (γ μ κ τ c : ℝ)
    (admissible : (ℝ → ℝ) → Prop) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ φ x : ℝ → ℝ, admissible φ → IsSolution γ μ κ τ φ x →
    (∀ s ∈ Icc (-τ) 0, |φ s - c| ≤ δ) →
    ∀ t, -τ ≤ t → |x t - c| ≤ ε) ∧
  (∀ φ x : ℝ → ℝ, admissible φ → IsSolution γ μ κ τ φ x →
    Tendsto x atTop (𝓝 c))

/-- **Global threshold dynamics.** Positive birth, mortality, competition and maturation
parameters give global nonnegative solutions for continuous nonnegative histories. A positive
equilibrium exists exactly when `R₀ > 1`; then it is unique and globally asymptotically stable
for strictly positive histories. At `R₀ ≤ 1`, every solution from a nonnegative history tends
to zero, including the critical case; at `R₀ < 1`, zero is globally asymptotically stable.

Every solution from a strictly positive history converges to a constant, excluding sustained
oscillations without asserting monotonicity. Increasing the delay strictly decreases `R₀`;
`τ ≥ log (γ / μ) / μ` is exactly the extinction regime. This threshold is positive exactly
when `γ > μ`; no such additional hypothesis is imposed on the dynamics.

Source: Lin, Hsu and Wolkowicz (2021), "Population Growth and Competition Models with Decay
and Competition Consistent Delay", Sections 2–3 (Lemma 1, Theorems 1–2, Corollary 1),
https://doi.org/10.48550/arXiv.2106.08205. Nonnegative histories include the boundary histories
in the extinction claim; stability uses the complete continuous history, and the solution
predicate uses a right derivative at zero. -/
theorem_wanted global_threshold_dynamics (γ μ κ τ : ℝ)
    (hγ : 0 < γ) (hμ : 0 < μ) (hκ : 0 < κ) (hτ : 0 < τ) :
    (∀ φ : ℝ → ℝ, NonnegativeHistory τ φ →
      ∃ x : ℝ → ℝ, IsSolution γ μ κ τ φ x ∧ ∀ t, -τ ≤ t → 0 ≤ x t) ∧
    ((∃ c : ℝ, IsPositiveEquilibrium γ μ κ τ c) ↔
      1 < reproductionNumber γ μ τ) ∧
    (reproductionNumber γ μ τ ≤ 1 → ∀ φ x : ℝ → ℝ,
      NonnegativeHistory τ φ → IsSolution γ μ κ τ φ x → Tendsto x atTop (𝓝 0)) ∧
    (reproductionNumber γ μ τ < 1 →
      GloballyAsymptoticallyStable γ μ κ τ 0 (NonnegativeHistory τ)) ∧
    (1 < reproductionNumber γ μ τ → ∃ c : ℝ,
      IsPositiveEquilibrium γ μ κ τ c ∧
      (∀ d : ℝ, IsPositiveEquilibrium γ μ κ τ d → d = c) ∧
      GloballyAsymptoticallyStable γ μ κ τ c (PositiveHistory τ)) ∧
    (∀ φ x : ℝ → ℝ, PositiveHistory τ φ → IsSolution γ μ κ τ φ x →
      ∃ c : ℝ, 0 ≤ c ∧ Tendsto x atTop (𝓝 c)) ∧
    (∀ τ₁ τ₂ : ℝ, 0 < τ₁ → τ₁ < τ₂ →
      reproductionNumber γ μ τ₂ < reproductionNumber γ μ τ₁) ∧
    (reproductionNumber γ μ τ ≤ 1 ↔ extinctionDelay γ μ ≤ τ) ∧
    (reproductionNumber γ μ τ < 1 ↔ extinctionDelay γ μ < τ) ∧
    (0 < extinctionDelay γ μ ↔ μ < γ)

end WantedExt.Biology.CompetitionConsistentDelayedLogisticWanted
