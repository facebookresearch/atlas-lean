/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Relativity.EinsteinKinematics

namespace WantedExt.Physics

open EinsteinKinematics

/-- **Relativistic composition of longitudinal and transverse velocities.**

For `c > 0` and a standard Lorentz boost with signed velocity `v`, `|v| < c`, the
frame `S'` moves along the unprimed x-axis. We use `boostTime` and `boostPosition` from
the kinematics of `lorentzBoost_kinematics`; Physlib's time coordinate is `c * t`.

An affine worldline `x = x₀ + u * t`, with `|u| ≤ c`, remains affine in primed
coordinates with velocity `u' = (u - v) / (1 - u * v / c²)` and intercept
`γ * x₀ * (1 - v² / c²) / (1 - u * v / c²)`, where `γ = LorentzGroup.γ (v / c)`.
The denominator is positive, the light-cone factorization holds, `|u'| ≤ c`, and
`|u'| = c` exactly when `|u| = c`, including both signed light-speed endpoints.
For `|u| < c`, `u = c * tanh a` and `v = c * tanh b` give `u' = c * tanh (a - b)`.

Transverse coordinates are unchanged by the boost. A worldline with `x' = 0`,
`y' = w * t'` and `z' = 0` has unprimed coordinates `(v * t, (w / γ) * t, 0)`;
its velocity is therefore `(v, w / γ, 0)`. No bound on the real speed `w` is assumed.
Uniform velocity is expressed by these coordinate worldlines, without derivatives.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. I, New Millennium Edition (Basic Books, 2010), §16-3,
https://www.feynmanlectures.caltech.edu/I_16.html.

Source: A. Einstein, *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 322 (1905),
891–921, §5, https://doi.org/10.1002/andp.19053221004, English translation:
https://www.fourmilab.ch/etexts/einstein/specrel/www/.

Source: D. Tong, *Dynamics and Relativity*, §§7.2.5 (Eq. (7.9)) and 7.3.2,
https://davidtong.org/pdfs/teaching/dynamics-and-relativity/dynrel.pdf. -/
public theorem_wanted relativistic_composition_of_velocities (c v : ℝ)
    (hc : 0 < c) (hv : |v| < c) :
    let C : SpeedOfLight := ⟨c, hc⟩
    let γ : ℝ := LorentzGroup.γ (v / c)
    (∀ u : ℝ, |u| ≤ c →
      let u' : ℝ := velocity C v u
      (0 < 1 - u * v / c ^ 2) ∧
      (u' = (u - v) / (1 - u * v / c ^ 2)) ∧
      (∀ x₀ t : ℝ,
        boostPosition C v t (x₀ + u * t) =
          u' * boostTime C v t (x₀ + u * t) +
            γ * x₀ * (1 - v ^ 2 / c ^ 2) / (1 - u * v / c ^ 2)) ∧
      (1 - u' ^ 2 / c ^ 2 =
        (1 - u ^ 2 / c ^ 2) * (1 - v ^ 2 / c ^ 2) / (1 - u * v / c ^ 2) ^ 2) ∧
      (|u'| ≤ c) ∧
      (|u'| = c ↔ |u| = c) ∧
      (∀ a b : ℝ, |u| < c → u = c * Real.tanh a → v = c * Real.tanh b →
        u' = c * Real.tanh (a - b))) ∧
    (∀ w t x y z : ℝ,
      boostPosition C v t x = 0 → y = w * boostTime C v t x → z = 0 →
        (x, y, z) = (v * t, (w / γ) * t, 0))

/-- A bundled proof of all the recorded longitudinal and transverse velocity laws. -/
def relativistic_composition_of_velocities_proof (c v : ℝ)
    (hc : 0 < c) (hv : |v| < c) :
    PLift (ProofWanted.Stmt (relativistic_composition_of_velocities c v hc hv)) := by
  refine ⟨?_⟩
  let C : SpeedOfLight := ⟨c, hc⟩
  dsimp only [ProofWanted.Stmt]
  constructor
  · intro u hu
    refine ⟨velocity_denominator_pos C v u hv hu, rfl,
      (fun x₀ t => velocity_worldline C v u x₀ t hv hu),
      velocity_identity C v u hv hu, velocity_bound C v u hv hu,
      velocity_eq_light_iff C v u hv hu, ?_⟩
    intro a b _ hua hvb
    rw [hua, hvb]
    exact velocity_rapidity C a b
  · intro w t x y z hx hy hz
    obtain ⟨hxt, hyt⟩ := transverse_worldline C v w t x y hv hx hy
    rw [hxt, hyt, hz]

end WantedExt.Physics
