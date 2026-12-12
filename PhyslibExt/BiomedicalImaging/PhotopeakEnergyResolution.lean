/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Photopeak energy resolution of a gamma spectrometer

`WantedExt.Physics.photopeak_energy_resolution` reports the peak energy together with the
fractional and percentage energy resolution of an isolated full-energy peak, and records that
the fractional resolution does not depend on the energy unit.

## References

D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014), §10.3.2.
https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf
-/

namespace WantedExt.Physics

/-- On a calibrated energy axis, let `spectrum` be the measured peak profile and `background`
the specified background. All energy coordinates use the same energy unit. The full-energy
peak at `E₀ > 0` has positive height above the background and is maximal in the measurement
window. Its half-height region in that window is the single interval `[Elo, Ehi]`, with
`Elo < E₀ < Ehi`; both endpoints have half the peak height after background subtraction.
These conditions specify the isolated peak whose full width at half maximum is `Ehi - Elo`.

The requested report contains the peak energy, fractional resolution and percentage resolution,
in that order. The fractional resolution is `R = (Ehi - Elo) / E₀`, and the percentage resolution
is `100 * R`, expressed in percent. The peak energy accompanies both resolutions. A common
positive change of energy unit leaves `R` unchanged; a width in channels must first be
converted to the energy unit used for `E₀`. No universal criterion for separating neighboring
peaks, Gaussian shape or symmetry is assumed.

Source: D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014),
§10.3.2, "Energy resolution," and Fig. 10.4.
https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf -/
public noncomputable def photopeak_energy_resolution (spectrum background : ℝ → ℝ)
    (window : Set ℝ) {E₀ Elo Ehi : ℝ} (hE₀ : 0 < E₀)
    (hcrossings : Elo < E₀ ∧ E₀ < Ehi)
    (hheight : 0 < spectrum E₀ - background E₀)
    (hpeak : IsMaxOn (fun E => spectrum E - background E) window E₀)
    (hhalfmax : {E ∈ window | (spectrum E₀ - background E₀) / 2 ≤
        spectrum E - background E} = Set.Icc Elo Ehi)
    (hleft : spectrum Elo - background Elo = (spectrum E₀ - background E₀) / 2)
    (hright : spectrum Ehi - background Ehi = (spectrum E₀ - background E₀) / 2) :
    {report : ℝ × ℝ × ℝ //
      report.1 = E₀ ∧
      report.2.1 = (Ehi - Elo) / E₀ ∧
      report.2.2 = 100 * report.2.1 ∧
      ∀ scale : ℝ, 0 < scale →
        report.2.1 = (scale * Ehi - scale * Elo) / (scale * E₀)} :=
  ⟨(E₀, (Ehi - Elo) / E₀, 100 * ((Ehi - Elo) / E₀)), rfl, rfl, rfl, fun scale hscale => by
    have hs : scale ≠ 0 := hscale.ne'
    have hE : E₀ ≠ 0 := hE₀.ne'
    dsimp only
    field_simp⟩

end WantedExt.Physics
