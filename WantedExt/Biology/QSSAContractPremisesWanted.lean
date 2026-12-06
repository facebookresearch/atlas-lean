/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten.QSSAContract

/-! # Satisfiability of the Michaelis–Menten QSSA trajectory premises -/

@[expose] public section

namespace WantedExt.Biology.QSSAContractPremisesWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- For positive forward rates and initial substrate and enzyme concentrations, and a
nonnegative backward rate, the reduced and full trajectory premises of the QSSA contract
are satisfiable for every real slow-time horizon `T`. The reduced trajectory starts at
`u 0 = 1` and stays positive at every nonnegative slow time. The full trajectory has the
standard initial data and satisfies the physical bounds on the matching real-time window.
If `T > 0`, that real-time window has positive length, and every `δ ∈ (0, T]` gives nonempty
substrate and complex windows. At `δ = T`, the complex window is a singleton.

Here `K_M = (kb + k₂) / k₁`, `κ = K_M / s₀` is `qssaKappa`, and
`t_S = (s₀ + K_M) / (k₂ * e₀)` is `slowTimeScale`. The reduced equation in
`IsReducedSolutionOn` uses `reducedField`. Existence follows from linear state/time
rescaling of `exists_reduced_solution`, and restriction of `exists_isSolution_nonneg`
with initial state `(s₀, 0, e₀, 0)` via `IsSolution.isSolutionOn`.
This states satisfiability of the trajectory premises; it asserts neither QSSA error bound.

Sources: ATLAS, "The hypotheses of the QSSA contract are satisfiable",
https://github.com/facebookresearch/atlas-lean; J. Eilertsen, S. Schnell and S. Walcher,
"Rigorous estimates for the quasi-steady state approximation of the Michaelis–Menten
reaction mechanism at low enzyme concentrations", Nonlinear Analysis: Real World
Applications 78 (2024), 104088, https://doi.org/10.1016/j.nonrwa.2024.104088;
https://arxiv.org/abs/2305.12602v2, Section 1, Equations (1) and (2) and initial values. -/
public theorem_wanted contract_premises_satisfiable (k₁ kb k₂ s₀ e₀ T : ℝ)
    (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 < k₂) (hs₀ : 0 < s₀) (he₀ : 0 < e₀) :
    (∃ u : ℝ → ℝ, IsReducedSolutionOn k₁ kb k₂ s₀ T u ∧
      ∀ θ : ℝ, 0 ≤ θ → 0 < u θ) ∧
    (∃ s c : ℝ → ℝ,
      IsSolutionOn k₁ kb k₂ e₀ (slowTimeScale k₁ kb k₂ s₀ e₀ * T) s c ∧
      s 0 = s₀ ∧ c 0 = 0 ∧
      ∀ t ∈ Set.Icc 0 (slowTimeScale k₁ kb k₂ s₀ e₀ * T),
        0 < s t ∧ 0 ≤ c t ∧ c t ≤ e₀) ∧
    (0 < T → 0 < slowTimeScale k₁ kb k₂ s₀ e₀ * T ∧
      ∀ δ ∈ Set.Ioc 0 T,
        (Set.Icc (0 : ℝ) T).Nonempty ∧ (Set.Icc δ T).Nonempty)

end WantedExt.Biology.QSSAContractPremisesWanted
