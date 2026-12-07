/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # The Compton scattering energy relation -/

open Set

namespace WantedExt.Physics

open Real InnerProductGeometry

/-- Let `m > 0` be the electron mass, `c > 0` the speed of light and `h > 0` Planck's constant. A
photon with energy `E > 0` and momentum `(E / c) • e`, for a unit vector `e` of `ℝ³`, collides
elastically with a free electron at rest. After the collision the photon has energy `E' > 0` and
momentum `(E' / c) • e'`, for a unit vector `e'` whose angle to `e` is `θ ∈ [0, π]`, and the
electron has momentum `pₑ` and energy `Eₑ = √((m c²)² + c² ‖pₑ‖²)`. Total energy
`E + m c² = E' + Eₑ` and total momentum `(E / c) • e = (E' / c) • e' + pₑ` are conserved. Then

* `E' = E / (1 + (E / (m c²)) (1 - cos θ))` and `1 / E' - 1 / E = (1 - cos θ) / (m c²)`;
* with `λ = h c / E` and `λ' = h c / E'`, the Compton shift is `λ' - λ = (h / (m c)) (1 - cos θ)`;
* the electron's kinetic energy is `Eₑ - m c² = E - E'`, and, as a function of the scattering angle
  by the first item, `θ ↦ E - E / (1 + (E / (m c²)) (1 - cos θ))` is `0` at `θ = 0` and strictly
  increasing on `[0, π]`.

The electron's binding energy is neglected: the target is free and at rest.

Source: MIT Department of Physics, *Compton Scattering* (Junior Lab guide, 8.13–8.14), Eq. (1) and
Eq. (C4); A. H. Compton, *A quantum theory of the scattering of X-rays by light elements*,
Physical Review 21 (1923), 483–502. -/
public theorem_wanted compton_scattering_energy {m c h E E' θ : ℝ} (hm : 0 < m) (hc : 0 < c)
    (hh : 0 < h) (hE : 0 < E) (hE' : 0 < E') (e e' pₑ : EuclideanSpace ℝ (Fin 3))
    (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (hθ : θ ∈ Icc 0 π) (hangle : angle e e' = θ)
    (hEnergy : E + m * c ^ 2 = E' + √((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2))
    (hMomentum : (E / c) • e = (E' / c) • e' + pₑ) :
    (E' = E / (1 + (E / (m * c ^ 2)) * (1 - cos θ)) ∧
      1 / E' - 1 / E = (1 - cos θ) / (m * c ^ 2)) ∧
    (h * c / E' - h * c / E = h / (m * c) * (1 - cos θ)) ∧
    (√((m * c ^ 2) ^ 2 + c ^ 2 * ‖pₑ‖ ^ 2) - m * c ^ 2 = E - E' ∧
      E - E / (1 + (E / (m * c ^ 2)) * (1 - cos 0)) = 0 ∧
      StrictMonoOn (fun φ : ℝ => E - E / (1 + (E / (m * c ^ 2)) * (1 - cos φ))) (Icc 0 π))

end WantedExt.Physics
