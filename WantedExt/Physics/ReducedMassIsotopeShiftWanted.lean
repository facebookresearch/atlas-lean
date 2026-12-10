/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-! # Reduced-mass isotope shift of hydrogenic lines -/

namespace WantedExt.Physics

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-- Reduced-mass isotope shift for equal-charge Coulomb-model hydrogenic atoms. The electron
and nuclear masses are positive, the atom masses are `μ_X = m_e * M_X / (m_e + M_X)`, and the
Coulomb couplings agree and are nonzero. For any common emission transition, the wavelength
ratio is `λ_D / λ_H = μ_H / μ_D = (1 + m_e / M_D) / (1 + m_e / M_H)`.

If `M_H < M_D`, the deuterium wavelength is shorter and the fractional shift
`δ = (λ_H - λ_D) / λ_H` lies strictly between zero and `ε / (1 + ε)`, where `ε = m_e / M_H`.
Conversely, every shift in that interval determines a unique positive nuclear mass consistent
with the ratio law, with `M_D / M_H = ε / (ε - δ * (1 + ε)) > 1`.

The wavelength hypotheses use `wavelength_inv_eq_rydbergWavenumber`: they hold for the
Physlib wavelengths of the two three-dimensional atoms. Physlib indexes levels from zero,
so their principal quantum numbers are `n₁ + 1` and `n₂ + 1`. The shared `SpeedOfLight`
contains its positivity condition. Only the reduced-mass effect is modeled.

Sources: MIT Department of Physics, *Optical Spectroscopy of Hydrogenic Atoms*, Junior Lab,
MIT OpenCourseWare 8.13–8.14 (2016–2017),
https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp17/;
University of Oxford, Physics Practical Course, script OP32,
https://www-teaching.physics.ox.ac.uk/practical_course/scripts/;
H. C. Urey, F. G. Brickwedde and G. M. Murphy, *A hydrogen isotope of mass 2 and its
concentration*, Physical Review 40(1), 1–15 (1932), https://doi.org/10.1103/PhysRev.40.1. -/
public theorem_wanted reduced_mass_isotope_shift
    (m_e M_H M_D : ℝ) (hm_e : 0 < m_e) (hM_H : 0 < M_H) (hM_D : 0 < M_D)
    (H D : QuantumMechanics.HydrogenAtom 3)
    (hH_mass : H.m = m_e * M_H / (m_e + M_H))
    (hD_mass : D.m = m_e * M_D / (m_e + M_D))
    (hk : H.k ≠ 0) (hcoupling : D.k = H.k)
    (c : SpeedOfLight) (n₁ n₂ : ℕ) (htransition : n₁ < n₂) (lam_H lam_D : ℝ)
    (hH_wavelength : lam_H⁻¹ =
      rydbergWavenumber (H.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat)
    (hD_wavelength : lam_D⁻¹ =
      rydbergWavenumber (D.rydbergFrequency / c) 1 n₁.succPNat n₂.succPNat) :
    let μ_H := m_e * M_H / (m_e + M_H)
    let μ_D := m_e * M_D / (m_e + M_D)
    let ε := m_e / M_H
    let δ := (lam_H - lam_D) / lam_H
    (lam_D / lam_H = μ_H / μ_D ∧ μ_H / μ_D = (1 + m_e / M_D) / (1 + ε)) ∧
      (M_H < M_D → lam_D < lam_H ∧ 0 < δ ∧ δ < ε / (1 + ε)) ∧
      (∀ δ' : ℝ, 0 < δ' → δ' < ε / (1 + ε) →
        ∃ M : ℝ, 0 < M ∧ (1 + m_e / M) / (1 + ε) = 1 - δ' ∧
          (∀ M' : ℝ, 0 < M' → (1 + m_e / M') / (1 + ε) = 1 - δ' → M' = M) ∧
          M / M_H = ε / (ε - δ' * (1 + ε)) ∧ 1 < M / M_H)

end WantedExt.Physics
