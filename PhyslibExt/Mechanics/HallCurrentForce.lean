/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hall thruster axial force transfer

## i. Overview

The acceleration zone is modeled by a measurable space with an arbitrary measure, interpreted
physically as volume. The fields are steady (functions of position alone), and the magnetic
field is nonzero and transverse to the unit thrust axis. The model takes ions to be unmagnetized,
so their force density is electric only, and takes the electron drift to be azimuthal
`E × B / |B|²`, with no axial component. Quasi-neutrality and pointwise zero net axial electron
force make the axial ion and Hall-current force densities equal. Integrating these integrable
scalar components gives the same signed force on the ions as on the Hall current.

The steady reaction model assumes both that the axial force on the magnets is equal and opposite
to the axial force on the Hall current and that the magnets transmit that force to the body.
Neither assumption is derived from the absence of axial field-momentum storage alone. The signed
body force is therefore the negative of the ion force, and thrust is its magnitude.

This is an axial identity for spatially varying steady fields, not a vector force equality, a
plasma-transport prediction, or an electrical port or efficiency model.

## ii. References

- Dan M. Goebel and Ira Katz, *Fundamentals of Electric Propulsion: Ion and Hall Thrusters*,
  JPL Space Science and Technology Series, 2008, §2.2, pp. 20–21, equations (2.2-10)–(2.2-15).
  <https://descanso.jpl.nasa.gov/SciTechBook/series1/Goebel__cmprsd_opt.pdf>
  The source uses physical charge and density inputs, spatially uniform fields, and cylindrical
  volume `2π r dr dz`. The identity here allows signed real inputs, spatially varying steady
  fields, and any measure on the acceleration zone, subject to the stated balance and
  integrability assumptions.
-/

namespace PhyslibExt.Mechanics.ElectricPropulsion

open MeasureTheory Matrix

/-- **Hall thruster thrust equals the Hall-current force.** In the acceleration zone `Ω` with
an arbitrary measure `μ`, interpreted as volume, take a unit axis `a` and steady, spatial fields
`E` and `B`. At every point, `B` is nonzero and `a · B = 0`, the plasma is quasi-neutral
(`q nᵢ = e nₑ`, where the species charges are `q` and `-e`), and the force density on the
unmagnetized ions is only `q nᵢ E`. Use the drift `vₑ = (B · B)⁻¹ (E × B)` and current density
`J = -e nₑ vₑ`, with `a · vₑ = 0` (azimuthal in the local axial–radial frame). The drift denominator
is nonzero by the assumption on `B`. Zero net axial electron momentum change is modeled by
`a · (-e nₑ E + J × B) = 0` pointwise. Assume the axial ion and Hall force densities are integrable.
In the steady reaction model with no axial field-momentum storage, assume that the signed force
on the magnets plus the integrated axial Hall-current force is zero and that the force on the
body equals that on the magnets. These two laws are model inputs, not consequences of steadiness
alone.

Then the axial ion force `Fᵢ` is the integral of `a · (q nᵢ E)`, which equals the integral of
`a · (J × B)`. The axial body force is the negative of both `Fᵢ` and the Hall-current force, and
the thrust magnitude (the absolute value of the axial body force) is `|Fᵢ|`, including zero.

The statement allows signed real charge and density inputs and an arbitrary measure; the source
uses physical densities and cylindrical volume `2π r dr dz`. Source: Dan M. Goebel and Ira Katz,
*Fundamentals of Electric Propulsion: Ion and Hall Thrusters*, §2.2, pp. 20–21,
equations (2.2-10)–(2.2-15). -/
public theorem hall_current_axial_force_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {axis : Fin 3 → ℝ} {E B ionForceDensity : Ω → Fin 3 → ℝ} {ni ne : Ω → ℝ}
    {q e magnetForce bodyForce : ℝ} (_hAxis : axis ⬝ᵥ axis = 1)
    (_hTransverse : ∀ x, axis ⬝ᵥ B x = 0) (_hNonzero : ∀ x, B x ≠ 0)
    (hNeutral : ∀ x, q * ni x = e * ne x)
    (hIon : ∀ x, ionForceDensity x = (q * ni x) • E x)
    (hIonIntegrable : Integrable (fun x => axis ⬝ᵥ ionForceDensity x) μ) :
    let ve (x : Ω) := (B x ⬝ᵥ B x)⁻¹ • (E x ⨯₃ B x)
    let J (x : Ω) := (-(e * ne x)) • ve x
    let axialHall (x : Ω) := axis ⬝ᵥ (J x ⨯₃ B x)
    let Fion := ∫ x, axis ⬝ᵥ ionForceDensity x ∂μ
    let Felectric := ∫ x, axis ⬝ᵥ ((q * ni x) • E x) ∂μ
    let Fhall := ∫ x, axialHall x ∂μ
    (∀ x, axis ⬝ᵥ ve x = 0) →
    (∀ x, axis ⬝ᵥ ((-(e * ne x)) • E x + J x ⨯₃ B x) = 0) →
    Integrable axialHall μ →
    magnetForce + Fhall = 0 →
    bodyForce = magnetForce →
    Fion = Felectric ∧ Felectric = Fhall ∧ bodyForce = -Fion ∧ bodyForce = -Fhall ∧
      |bodyForce| = |Fion| := by
  intro ve J axialHall Fion Felectric Fhall _hAzimuthal hBalance hHallIntegrable hReaction hTransfer
  have hElectric : Fion = Felectric :=
    integral_congr_ae <| .of_forall fun x => congrArg (axis ⬝ᵥ ·) (hIon x)
  have hZero : (∫ x, (-(axis ⬝ᵥ ionForceDensity x) + axialHall x) ∂μ) = 0 := by
    calc
      _ = ∫ _ : Ω, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        exact .of_forall fun x => by
          simpa only [dotProduct_add, ← hNeutral x, neg_smul, dotProduct_neg, ← hIon x]
            using hBalance x
      _ = 0 := by simp
  have hSum : (∫ x, (-(axis ⬝ᵥ ionForceDensity x) + axialHall x) ∂μ) = -Fion + Fhall := by
    simpa only [Pi.neg_apply, integral_neg] using integral_add hIonIntegrable.neg hHallIntegrable
  have hHall : Fhall = Fion := by
    exact sub_eq_zero.mp (by simpa only [neg_add_eq_sub] using hSum.symm.trans hZero)
  have hBody : bodyForce = -Fhall := hTransfer.trans (add_eq_zero_iff_eq_neg.mp hReaction)
  have hBodyIon : bodyForce = -Fion := hBody.trans (congrArg Neg.neg hHall)
  exact ⟨hElectric, hElectric.symm.trans hHall.symm, hBodyIon, hBody, by rw [hBodyIon, abs_neg]⟩

end PhyslibExt.Mechanics.ElectricPropulsion
