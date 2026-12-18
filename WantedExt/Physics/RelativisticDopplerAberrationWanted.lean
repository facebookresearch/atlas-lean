/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Relativity.EinsteinKinematics
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # Relativistic Doppler shift and aberration of light -/

namespace WantedExt.Physics

open Real

/-- **Invariant wave phase gives the relativistic Doppler shift and aberration of light.**

Let `c > 0` be the speed of light and `|v| < c` the signed speed of the frame `S'`
along the `x` axis of `S`, with `β = v / c` and Lorentz factor `γ = γ(β)`.
A plane wave of angular frequency `ω` and wave vector `k = (kx, ky, kz)` in `S`
has phase `ω * t - (kx * x + ky * y + kz * z)`, and in `S'` the phase
`ω' * t' - (kx' * x' + ky' * y + kz' * z)` with the standard-boost coordinates
`t' = boostTime t x`, `x' = boostPosition t x` and unchanged transverse
coordinates. If the two phases agree for all `t x y z`, then frequency and wave
vector transform as `ω' = γ * (ω - v * kx)`,
`kx' = γ * (kx - v * ω / c ^ 2)`, `ky' = ky` and `kz' = kz`.

For light, `ω = c * ‖k‖ > 0`; write `kx = ‖k‖ * cos θ` in `S` and
`kx' = ‖k'‖ * cos θ'` in `S'`, both angles measured from the positive `x` axis
in their respective frames. Then `ω' = c * ‖k'‖` and

* the relativistic Doppler shift `ω' = γ * ω * (1 - β * cos θ)`;
* the aberration of light `cos θ' = (cos θ - β) / (1 - β * cos θ)`.

Special cases: `θ = 0` gives `ω' = ω * √((1 - β) / (1 + β))`; `θ = π` gives
`ω' = ω * √((1 + β) / (1 - β))`; light received at right angles in `S'`
(`cos θ' = 0`) has `ω' = ω / γ`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), [§§34-6–34-8](https://www.feynmanlectures.caltech.edu/I_34.html).

Source: A. Einstein, *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 322 (1905),
891–921, [§7](https://doi.org/10.1002/andp.19053221004). -/
public theorem_wanted relativistic_doppler_aberration
    {c v ω ω' kx ky kz kx' ky' kz' θ θ' : ℝ}
    (hc : 0 < c) (hv : |v| < c)
    (k k' : EuclideanSpace ℝ (Fin 3))
    (hk0 : k 0 = kx) (hk1 : k 1 = ky) (hk2 : k 2 = kz)
    (hk0' : k' 0 = kx') (hk1' : k' 1 = ky') (hk2' : k' 2 = kz')
    (hphase : ∀ t x y z : ℝ, ω * t - (kx * x + ky * y + kz * z) =
      ω' * EinsteinKinematics.boostTime ⟨c, hc⟩ v t x -
        (kx' * EinsteinKinematics.boostPosition ⟨c, hc⟩ v t x + ky' * y + kz' * z)) :
    let β := v / c
    let γ := LorentzGroup.γ (v / c)
    (ω' = γ * (ω - v * kx) ∧
      kx' = γ * (kx - v * ω / c ^ 2) ∧ ky' = ky ∧ kz' = kz) ∧
    (0 < ω → ω = c * ‖k‖ → kx = ‖k‖ * cos θ → kx' = ‖k'‖ * cos θ' →
      (ω' = c * ‖k'‖ ∧
        ω' = γ * ω * (1 - β * cos θ) ∧
        cos θ' = (cos θ - β) / (1 - β * cos θ) ∧
        (θ = 0 → ω' = ω * √((1 - β) / (1 + β))) ∧
        (θ = π → ω' = ω * √((1 + β) / (1 - β))) ∧
        (cos θ' = 0 → ω' = ω / γ)))

end WantedExt.Physics
