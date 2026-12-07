/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination

/-!
# Global stability in the mumps model with vertical transmission and leaky vaccination

The SVEIL model, its feasible region `Ω`, the disease-free equilibrium `P₀`, the threshold
theorem (Theorem 1) and the unique endemic equilibrium for `R₀ > 1` (Proposition 1) are in
`Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination`. The two global stability
theorems of the source are recorded below: Theorem 2, the global asymptotic stability of `P₀` in
`Ω` for `R₀ ≤ 1`, and Theorem 3, the global asymptotic stability of the endemic equilibrium for
`R₀ > 1` without vertical transmission or vaccination of exposed individuals
(`ρ = ε₁ = 0`), on the states of `Ω` that carry infection.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted

open Filter Topology
open Domains.Biology.Epidemiology.VerticalTransmissionLeakyVaccination

/-- **Theorem 2, global stability of the disease-free equilibrium.** For admissible parameters with
`R₀ ≤ 1`, the disease-free equilibrium `P₀` is stable for forward solutions in `Ω` (for every
`η > 0` there is `δ > 0` such that a forward solution starting in `Ω` within `δ` of `P₀` stays
within `η` of `P₀`), and every forward solution starting in `Ω` tends to `P₀`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 2 and
Appendix B. -/
theorem_wanted dfe_globallyStable {p : Params} (hp : p.IsAdmissible) (hR : R0 p ≤ 1) :
    (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - dfe p‖ < δ → ∀ t, 0 ≤ t → ‖x t - dfe p‖ < η) ∧
    ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible → Tendsto x atTop (𝓝 (dfe p))

/-- **Theorem 3, global stability of the endemic equilibrium.** For admissible parameters with
`ρ = 0`, `ε₁ = 0`, `0 < ε`, `0 < γ < 1` and `R₀ > 1`, let `x⋆` be an equilibrium in `Ω` with `E > 0`
(it exists and is unique by `existsUnique_endemic`). Then `x⋆` is stable for forward solutions in
`Ω`, and every forward solution that starts in `Ω` with `E + I + L > 0` tends to `x⋆`.

Source: Y. Li, X. Liu and L. Wang, *Modelling the transmission dynamics and control of mumps in
mainland China*, Int. J. Environ. Res. Public Health 15 (2018), 33, Section 3, Theorem 3 and
Appendix B. -/
theorem_wanted endemic_globallyStable {p : Params} (hp : p.IsAdmissible) (hρ : p.ρ = 0)
    (hε₁ : p.ε₁ = 0) (hε : 0 < p.ε) (hγ₀ : 0 < p.γ) (hγ₁ : p.γ < 1) (hR : 1 < R0 p)
    {xstar : State} (hxstar : xstar ∈ feasible) (hf : field p xstar = 0)
    (hE : 0 < xstar (Sum.inl (Sum.inl 0))) :
    (∀ η > 0, ∃ δ > 0, ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      ‖x 0 - xstar‖ < δ → ∀ t, 0 ≤ t → ‖x t - xstar‖ < η) ∧
    ∀ x : ℝ → State, IsSolution p x → x 0 ∈ feasible →
      0 < x 0 (Sum.inl (Sum.inl 0)) + x 0 (Sum.inl (Sum.inr 0)) + x 0 (Sum.inl (Sum.inr 1)) →
      Tendsto x atTop (𝓝 xstar)

end WantedExt.Biology.Epidemiology.VerticalTransmissionLeakyVaccinationWanted
