/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.MichaelisMenten.QSSAContract
import Domains.Biology.Dynamics.MichaelisMenten.Trajectories
import Domains.Biology.Dynamics.MichaelisMenten.UniformBound

/-! # Satisfiability of the Michaelis–Menten QSSA trajectory premises

For positive forward and catalytic rates, positive initial substrate and enzyme, and a
nonnegative backward rate, the trajectory premises of the QSSA contract are satisfiable on
every slow-time window. `contract_premises_satisfiable` provides a reduced solution that
stays positive (`exists_reduced_solution` at `K := κ`, `k₂ := 1 + κ`, started at `1`), a full
solution on the matching real-time window (`exists_isSolution_nonneg` at `(s₀, 0, e₀, 0)`,
restricted by `IsSolution.isSolutionOn`) with the standard data and the physical bounds
`0 < s`, `0 ≤ c ≤ e₀` (nonnegativity plus enzyme conservation), and, when `T > 0`, a window
of positive length on which every `δ ∈ (0, T]` gives nonempty substrate and complex windows.
This states satisfiability of the trajectory premises; it asserts neither QSSA error bound.

## References

* ATLAS, "The hypotheses of the QSSA contract are satisfiable",
  https://github.com/facebookresearch/atlas-lean.
* J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady state
  approximation of the Michaelis–Menten reaction mechanism at low enzyme concentrations",
  Nonlinear Analysis: Real World Applications 78 (2024), 104088,
  https://doi.org/10.1016/j.nonrwa.2024.104088; https://arxiv.org/abs/2305.12602v2, Section 1,
  Equations (1) and (2) and initial values.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.MichaelisMenten.QSSAContractPremises

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- For positive forward rates and initial substrate and enzyme concentrations, and a
nonnegative backward rate, the reduced and full trajectory premises of the QSSA contract
are satisfiable for every real slow-time horizon `T`. The reduced trajectory starts at
`u 0 = 1` and stays positive at every nonnegative slow time. The full trajectory has the
standard initial data and satisfies the physical bounds on the matching real-time window.
If `T > 0`, that real-time window has positive length, and every `δ ∈ (0, T]` gives nonempty
substrate and complex windows.

Here `K_M = (kb + k₂) / k₁`, `κ = K_M / s₀` is `qssaKappa`, and
`t_S = (s₀ + K_M) / (k₂ * e₀)` is `slowTimeScale`. The reduced equation in
`IsReducedSolutionOn` uses `reducedField`. Existence applies `exists_reduced_solution` at
`K := κ`, `k₂ := 1 + κ`, started at `1`, and restricts `exists_isSolution_nonneg` with
initial state `(s₀, 0, e₀, 0)` via `IsSolution.isSolutionOn`.
This states satisfiability of the trajectory premises; it asserts neither QSSA error bound.

Sources: ATLAS, "The hypotheses of the QSSA contract are satisfiable",
https://github.com/facebookresearch/atlas-lean; J. Eilertsen, S. Schnell and S. Walcher,
"Rigorous estimates for the quasi-steady state approximation of the Michaelis–Menten
reaction mechanism at low enzyme concentrations", Nonlinear Analysis: Real World
Applications 78 (2024), 104088, https://doi.org/10.1016/j.nonrwa.2024.104088;
https://arxiv.org/abs/2305.12602v2, Section 1, Equations (1) and (2) and initial values. -/
public theorem contract_premises_satisfiable (k₁ kb k₂ s₀ e₀ T : ℝ)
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
        (Set.Icc (0 : ℝ) T).Nonempty ∧ (Set.Icc δ T).Nonempty) := by
  have hK : 0 < michaelisConstant k₁ kb k₂ := michaelisConstant_pos hk₁ hkb hk₂
  have hκ : 0 < qssaKappa k₁ kb k₂ s₀ := qssaKappa_pos hk₁ hkb hk₂ hs₀
  obtain ⟨S, hS, hS0, hSpos⟩ :=
    exists_reduced_solution (k₂ := 1 + qssaKappa k₁ kb k₂ s₀)
      (K := qssaKappa k₁ kb k₂ s₀) (s₀ := (1 : ℝ)) hκ one_pos
  obtain ⟨s, c, e, p, hsol, hs0, hc0, he0, -, hnn, hconsE, -, hpos⟩ :=
    exists_isSolution_nonneg (s₀ := s₀) (c₀ := (0 : ℝ)) (e₀ := e₀) (p₀ := (0 : ℝ))
      hk₁.le hkb hk₂.le hs₀.le le_rfl he₀.le le_rfl
  have hecons : e 0 + c 0 = e₀ := by simp [he0, hc0]
  have htS : 0 < slowTimeScale k₁ kb k₂ s₀ e₀ := by
    unfold slowTimeScale
    exact div_pos (add_pos hs₀ hK) (mul_pos hk₂ he₀)
  refine ⟨⟨S, ⟨hS0, fun θ _ => hS θ⟩, fun θ _ => hSpos θ⟩, ?_, ?_⟩
  · refine ⟨s, c, hsol.isSolutionOn hecons _, hs0, hc0, fun t ht => ?_⟩
    refine ⟨(hpos t ht.1).1 hs₀, (hnn t ht.1).2.1, ?_⟩
    have h2 : 0 ≤ e t := (hnn t ht.1).2.2.1
    have hE : e t + c t = e₀ + 0 := hconsE t ht.1
    linarith
  · intro hT
    exact ⟨mul_pos htS hT, fun δ hδ => ⟨⟨T, hT.le, le_rfl⟩, ⟨δ, le_rfl, hδ.2⟩⟩⟩

end Domains.Biology.Dynamics.MichaelisMenten.QSSAContractPremises
