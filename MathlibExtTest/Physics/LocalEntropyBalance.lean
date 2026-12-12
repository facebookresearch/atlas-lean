/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.LocalEntropyBalance
import Mathlib.Tactic.Linarith

/-!
# Quantitative local entropy production

`MathlibExtTest.Physics.LocalEntropyBalance.positive_production` specializes the volume,
conservative balance, and flux-force conclusions to two species with heat contribution
`-1 / 4`, diffusion contribution `-1 / 2`, and viscous contribution `3 / 2`.
Their sum is strictly positive, although the heat and diffusion contributions are negative.

The mathematical sources are S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics*
(North-Holland, 1962; Dover, 1984), Chapter III, Sections 2–3, Eqs. (15)–(23);
I. Prigogine, *Introduction to Thermodynamics of Irreversible Processes*, 3rd ed.
(Interscience, 1967), Chapter III; H. B. Callen, *Thermodynamics and an Introduction to
Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 14.
-/

namespace MathlibExtTest.Physics.LocalEntropyBalance

open WantedExt.Physics
open scoped BigOperators

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Event" => ℝ × Space

/-- For two species satisfying the local differentiability, positivity, normalization,
continuity, species and energy balances, and Gibbs relation below, density one and velocity
divergence three give material volume derivative three. Heat contribution `-1 / 4`, diffusion
contribution `-1 / 2`, and viscous contribution `3 / 2` give conservative entropy production
`3 / 4 > 0`. This is `MathlibExtTest.Physics.LocalEntropyBalance.positive_production`. -/
private theorem positive_production
    (z : Event)
    (ρ e s T P : Event → ℝ) (velocity : Event → Space)
    (c μ : Fin 2 → Event → ℝ) (J : Fin 2 → Event → Space) (Jq : Event → Space)
    (stress : Event → Fin 3 → Fin 3 → ℝ)
    (hρ : 0 < ρ z) (hT : 0 < T z)
    (hρ_diff : DifferentiableAt ℝ ρ z)
    (he_diff : DifferentiableAt ℝ e z)
    (hs_diff : DifferentiableAt ℝ s z)
    (hT_diff : DifferentiableAt ℝ T z)
    (hP_diff : DifferentiableAt ℝ P z)
    (hvelocity_diff : DifferentiableAt ℝ velocity z)
    (hc_diff : ∀ α, DifferentiableAt ℝ (c α) z)
    (hμ_diff : ∀ α, DifferentiableAt ℝ (μ α) z)
    (hJ_diff : ∀ α, DifferentiableAt ℝ (J α) z)
    (hJq_diff : DifferentiableAt ℝ Jq z)
    (hstress_diff : DifferentiableAt ℝ stress z)
    (hc_sum : ∑ α : Fin 2, c α z = 1)
    (hJ_sum : ∑ α : Fin 2, J α z = 0)
    (hmass : deriv (fun t => ρ (t, z.2)) z.1 +
      entropyDivergence (fun w => ρ w • velocity w) z = 0)
    (hspecies : ∀ α, ρ z * entropyMaterialDeriv velocity (c α) z =
      -entropyDivergence (J α) z)
    (henergy : ρ z * entropyMaterialDeriv velocity e z =
      -entropyDivergence Jq z - P z * entropyDivergence velocity z +
        entropyViscousPower velocity stress z)
    (hgibbs : T z * entropyMaterialDeriv velocity s z =
      entropyMaterialDeriv velocity e z +
        P z * entropyMaterialDeriv velocity (fun w => 1 / ρ w) z -
        ∑ α : Fin 2, μ α z * entropyMaterialDeriv velocity (c α) z)
    (hρunit : ρ z = 1) (hdivu : entropyDivergence velocity z = 3)
    (hheat : inner ℝ (Jq z) (gradient (fun x => 1 / T (z.1, x)) z.2) = -1 / 4)
    (hdiff : (∑ α : Fin 2, inner ℝ (J α z)
      (-gradient (fun x => μ α (z.1, x) / T (z.1, x)) z.2)) = -1 / 2)
    (hvisc : (1 / T z) * entropyViscousPower velocity stress z = 3 / 2) :
    let Js : Event → Space := fun w =>
      (1 / T w) • (Jq w - ∑ α : Fin 2, μ α w • J α w)
    entropyMaterialDeriv velocity (fun w => 1 / ρ w) z = 3 ∧
      deriv (fun t => ρ (t, z.2) * s (t, z.2)) z.1 +
        entropyDivergence (fun w => (ρ w * s w) • velocity w + Js w) z = 3 / 4 ∧
      0 < deriv (fun t => ρ (t, z.2) * s (t, z.2)) z.1 +
        entropyDivergence (fun w => (ρ w * s w) • velocity w + Js w) z := by
  have h := local_entropy_balance 2 (by decide) z ρ e s T P velocity c μ J Jq stress
    hρ hT hρ_diff he_diff hs_diff hT_diff hP_diff hvelocity_diff hc_diff hμ_diff
    hJ_diff hJq_diff hstress_diff hc_sum hJ_sum hmass hspecies henergy hgibbs
  dsimp only at h ⊢
  obtain ⟨hv, hb, hf⟩ := h
  rw [hρunit, one_mul, hdivu] at hv
  rw [hheat, hdiff, hvisc] at hf
  refine ⟨hv, ?_, ?_⟩ <;> linarith [hb, hf]

end MathlibExtTest.Physics.LocalEntropyBalance
