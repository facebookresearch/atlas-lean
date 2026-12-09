/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Ring.Real

/-! # Uncertainty estimate of the hydrogen ground state -/

open Set Filter Topology

namespace WantedExt.Physics

/-- For `ℏ, m, κ > 0`, estimate the kinetic energy of an electron confined to radius `a > 0`
by `ℏ ^ 2 / (2 * m * a ^ 2)`. The resulting trial energy
`E a = ℏ ^ 2 / (2 * m * a ^ 2) - κ / a` is strictly decreasing on `(0, a₀]` and strictly
increasing on `[a₀, ∞)`, where `a₀ = ℏ ^ 2 / (m * κ) > 0`. It attains its global minimum
over positive radii at `a₀`, with value `-m * κ ^ 2 / (2 * ℏ ^ 2)`. The energy tends to
`+∞` as `a → 0⁺` and to zero from below as `a → +∞`.

For the Coulomb interaction, `κ = e² / (4π ε₀)`. This is the nonrelativistic estimate with
a fixed point proton; its prefactor depends on the chosen kinetic-energy estimate.

Source: N. Walet, *Quantum Mechanics*, Section 12.1, "The Uncertainty Principle",
[LibreTexts edition](https://phys.libretexts.org/Bookshelves/Quantum_Mechanics/Quantum_Mechanics_%28Walet%29/12%3A_Quantum_Mechanics_of_the_Hydrogen_Atom/12.01%3A_The_Uncertainty_Principle).
Further reading: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume I, Chapter 38, [online edition](https://www.feynmanlectures.caltech.edu/I_38.html). -/
public theorem_wanted hydrogen_ground_state_uncertainty_estimate
    {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hκ : 0 < κ) :
    let E : ℝ → ℝ := fun a => ℏ ^ 2 / (2 * m * a ^ 2) - κ / a
    let a₀ : ℝ := ℏ ^ 2 / (m * κ)
    0 < a₀ ∧
    StrictAntiOn E (Ioc 0 a₀) ∧
    StrictMonoOn E (Ici a₀) ∧
    IsMinOn E (Ioi 0) a₀ ∧
    E a₀ = -(m * κ ^ 2) / (2 * ℏ ^ 2) ∧
    Tendsto E (𝓝[>] 0) atTop ∧
    Tendsto E atTop (𝓝[<] 0)

end WantedExt.Physics
