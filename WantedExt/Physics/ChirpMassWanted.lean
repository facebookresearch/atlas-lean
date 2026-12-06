/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Astrophysics.BinaryChirpMass

/-! # Chirp mass of a binary -/

namespace WantedExt.Physics

open Astrophysics.Binary

/-- For positive component masses measured in the same units, the chirp mass has the component,
reduced-mass and symmetric-ratio formulas. It is symmetric and positively homogeneous of degree
one. The symmetric mass ratio lies in `(0, 1/4]`, and the chirp mass is at most `4^(-3/5)` times
the total mass; both bounds are attained exactly for equal masses. The chirp mass and symmetric
ratio recover the total mass and the components, with the heavier component first. Every positive
chirp mass and admissible ratio arise from such a pair, whereas the chirp mass alone admits both
an equal-mass pair and a strictly unequal-mass pair. Its `10/3` power is `μ² M^(4/3)`. For redshift
`z > -1`, ensuring positive detector-frame masses, scaling the source masses by `1 + z` scales the
chirp mass by `1 + z`.

These are mass-algebra statements. The leading-order inspiral frequency evolution and the
quadrupole luminosity of a circular binary motivate the chirp-mass combinations; waveform
dynamics and inference are not formalized here.

Sources: L. S. Finn and D. F. Chernoff, *Physical Review D* 47 (1993), 2198–2219,
https://doi.org/10.1103/PhysRevD.47.2198; C. Cutler and É. É. Flanagan, *Physical Review D* 49
(1994), 2658–2697, §II.C, Eqs. (16) and (19), pp. 15–16 of
https://arxiv.org/abs/gr-qc/9402014v1, https://doi.org/10.1103/PhysRevD.49.2658;
B. P. Abbott et al., *Physical Review Letters* 116 (2016), 061102,
https://doi.org/10.1103/PhysRevLett.116.061102. -/
public theorem_wanted chirp_mass {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    let M := m₁ + m₂
    let μ := m₁ * m₂ / M
    let η := m₁ * m₂ / M ^ 2
    let c := chirpMass m₁ m₂
    η = μ / M ∧
    c = (m₁ * m₂) ^ (3 / 5 : ℝ) / M ^ (1 / 5 : ℝ) ∧
    c = μ ^ (3 / 5 : ℝ) * M ^ (2 / 5 : ℝ) ∧
    c = η ^ (3 / 5 : ℝ) * M ∧
    c = chirpMass m₂ m₁ ∧
    (∀ k : ℝ, 0 < k → chirpMass (k * m₁) (k * m₂) = k * c) ∧
    0 < η ∧ η ≤ 1 / 4 ∧ (η = 1 / 4 ↔ m₁ = m₂) ∧
    c ≤ (4 : ℝ) ^ (-(3 / 5 : ℝ)) * M ∧
    (c = (4 : ℝ) ^ (-(3 / 5 : ℝ)) * M ↔ m₁ = m₂) ∧
    (m₂ ≤ m₁ →
      M = η ^ (-(3 / 5 : ℝ)) * c ∧
      m₁ = M * (1 + Real.sqrt (1 - 4 * η)) / 2 ∧
      m₂ = M * (1 - Real.sqrt (1 - 4 * η)) / 2) ∧
    (∀ c₀ η₀ : ℝ, 0 < c₀ → 0 < η₀ → η₀ ≤ 1 / 4 →
      ∃ x y : ℝ, 0 < y ∧ y ≤ x ∧ x * y / (x + y) ^ 2 = η₀ ∧ chirpMass x y = c₀) ∧
    (∀ c₀ : ℝ, 0 < c₀ →
      ∃ a x y : ℝ, 0 < a ∧ 0 < y ∧ y < x ∧ chirpMass a a = c₀ ∧ chirpMass x y = c₀) ∧
    c ^ (10 / 3 : ℝ) = μ ^ 2 * M ^ (4 / 3 : ℝ) ∧
    (∀ z : ℝ, -1 < z →
      chirpMass ((1 + z) * m₁) ((1 + z) * m₂) = (1 + z) * c)

end WantedExt.Physics
