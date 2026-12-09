/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ConstantInfluxCompetition

/-!
# Equilibrium regimes of the constant-influx normal–tumour competition model

The global part of Theorem 1 of Fassoni and Yang for the model of
`Domains.Biology.CancerGenomics.ConstantInfluxCompetition`,

  `N' = r_N - μ_N N - β₁ N A`,  `A' = r_A A (1 - A / K_A) - β₃ N A - (μ_A + ε_A) A`.

Theorem 1 states the equilibria and their stability in three parameter regimes: global
attraction to the cancer-free equilibrium `P₀`, bistability of `P₀` and the tumour equilibrium
`P₂` separated by the stable curve of the saddle `P₁`, and global attraction to `P₂` from states
with tumour cells. Its global clauses rest on the Poincaré–Bendixson theorem and on the stable
manifold of the saddle `P₁`.

Source: A. C. Fassoni and H. M. Yang, *An ecological resilience perspective on cancer: insights
from a toy model*, arXiv:1604.08921 (2016), Sections 2 and 3, Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ConstantInfluxCompetitionWanted

open Domains.Biology.CancerGenomics.ConstantInfluxCompetition

/-- **Equilibrium regimes of the constant-influx normal–tumour competition model.** Let
`N' = r_N - μ_N N - β₁ N A` and `A' = r_A A (1 - A / K_A) - β₃ N A - (μ_A + ε_A) A` with
`r_N, μ_N, r_A, K_A, β₁, β₃ > 0`, `μ_A, ε_A ≥ 0` and `l_A = r_A - (μ_A + ε_A) > 0`, states
`x = (N, A)` with `x 0 = N` and `x 1 = A`, and the nonnegative quadrant `Q = {x | x ≥ 0}`. Let
`β₁th = μ_N r_A / (l_A K_A)`, `β₃th = (μ_N / r_N) l_A`, `η = r_A r_N (β₃ - β₃th) / (K_A l_A²)`
and `β₁Δth = β₁th + 2 η + 2 √(η (β₁th + η))`; let `P₀ = (r_N / μ_N, 0)` and
`Pᵢ = (r_N / (μ_N + β₁ Aᵢ), Aᵢ)`, where `A₁ ≤ A₂` are the roots of `a A² + b A + c = 0` with
`a = β₁ r_A / K_A`, `b = l_A (β₁th - β₁)` and `c = r_N (β₃ - β₃th)`.

A forward solution has two-sided derivative given by the field at every `t ≥ 0`. A point is
locally asymptotically stable if it is Lyapunov stable and attracts every forward solution that
starts close enough to it; its basin is the set of initial states from which every forward
solution converges to it; it is globally asymptotically stable on a set `S` if it is locally
asymptotically stable and `S` lies in its basin.

1. (Cure.) If `β₃ > β₃th` and `β₁ < β₁Δth`, then `P₀` is the only equilibrium in `Q`, and it is
   globally asymptotically stable on `Q`.
2. (Bistability.) If `β₃ > β₃th` and `β₁ > β₁Δth`, then `0 < A₁ < A₂`, the equilibria in `Q` are
   exactly `P₀`, `P₁` and `P₂`, `P₀` and `P₂` are locally asymptotically stable, and `P₁` is a
   saddle (its Jacobian has negative determinant). Its stable set `W = basin P₁ ∩ Q` is the
   separatrix between the basins of `P₀` and `P₂`: every state of `Q` lies in the basin of one
   of the three equilibria; the basins of `P₀` and `P₂` are relatively open in `Q`; `W` is the
   set of points of `Q` in the closure of both of them; and `W` is a curve through `P₁`, the
   image of an interval `I` having `0` in its interior under a map `γ` continuous and injective
   on `I` with `γ 0 = P₁`.
3. (Cancer.) If `β₃ < β₃th`, then the equilibria in `Q` are exactly `P₀` and `P₂`, and `P₂` is
   globally asymptotically stable on the states of `Q` with `A > 0`.

Source: A. C. Fassoni and H. M. Yang, *An ecological resilience perspective on cancer: insights
from a toy model*, arXiv:1604.08921 (2016), Section 3.1 (cases I–III) and Section 3.3,
Theorem 1. -/
public theorem_wanted equilibrium_regimes (p : Params) :
    (p.β₃th < p.β₃ → p.β₁ < p.β₁Δth →
      (∀ x ∈ Set.Ici (0 : Fin 2 → ℝ), p.field x = 0 ↔ x = p.P₀) ∧
        p.IsGloballyAsymptoticallyStableOn (Set.Ici 0) p.P₀) ∧
    (p.β₃th < p.β₃ → p.β₁Δth < p.β₁ →
      (∀ x ∈ Set.Ici (0 : Fin 2 → ℝ), p.field x = 0 ↔ x = p.P₀ ∨ x = p.P₁ ∨ x = p.P₂) ∧
        0 < p.A₁ ∧ p.A₁ < p.A₂ ∧
        p.IsLocallyAsymptoticallyStable p.P₀ ∧ p.IsLocallyAsymptoticallyStable p.P₂ ∧
        (p.jacobian p.P₁).det < 0 ∧
        Set.Ici 0 ⊆ p.basin p.P₀ ∪ p.basin p.P₁ ∪ p.basin p.P₂ ∧
        (∃ U V : Set (Fin 2 → ℝ), IsOpen U ∧ IsOpen V ∧
          p.basin p.P₀ ∩ Set.Ici 0 = U ∩ Set.Ici 0 ∧ p.basin p.P₂ ∩ Set.Ici 0 = V ∩ Set.Ici 0) ∧
        p.basin p.P₁ ∩ Set.Ici 0 =
          Set.Ici 0 ∩ closure (p.basin p.P₀ ∩ Set.Ici 0) ∩ closure (p.basin p.P₂ ∩ Set.Ici 0) ∧
        ∃ γ : ℝ → Fin 2 → ℝ, ∃ I : Set ℝ, I.OrdConnected ∧ (0 : ℝ) ∈ interior I ∧
          ContinuousOn γ I ∧ Set.InjOn γ I ∧ γ 0 = p.P₁ ∧ γ '' I = p.basin p.P₁ ∩ Set.Ici 0) ∧
    (p.β₃ < p.β₃th →
      (∀ x ∈ Set.Ici (0 : Fin 2 → ℝ), p.field x = 0 ↔ x = p.P₀ ∨ x = p.P₂) ∧
        p.IsGloballyAsymptoticallyStableOn {x | 0 ≤ x ∧ 0 < x 1} p.P₂)

end WantedExt.Biology.CancerGenomics.ConstantInfluxCompetitionWanted
