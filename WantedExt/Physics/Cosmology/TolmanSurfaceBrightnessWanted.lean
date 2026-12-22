/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Tolman surface brightness dimming -/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff

namespace WantedExt.Physics.Cosmology

/-- **Tolman's surface brightness theorem.** Let `(M, g)` be a time-oriented spacetime, `h > 0`
Planck's constant and `c > 0` the speed of light. Photons are described, in geometric optics and
without absorption, emission or scattering, by a distribution function `f` on the tangent bundle
(photon number per `d³x d³p`) that is constant along every future null geodesic
(the Liouville equation of the geodesic spray, momentum = affinely parametrized velocity). Let
`γ` be a future null geodesic, `λ ∈ [λ_S, λ_O]`, tangent `k`, from a source with four-velocity
`u_S` to an observer with four-velocity `u_O`, `E_X = -g(u_X, k)` and `1 + z = E_S/E_O`. A photon
of frequency `ν` measured by `u_X` on this ray has momentum `(hν/E_X) k`, and the specific
intensity is `I_ν = (h⁴ν³/c²) f`.

Then `I_ν/ν³` is constant along the ray: `I^O(ν)/ν³ = I^S((1+z)ν)/((1+z)ν)³`, so
`I^O(ν) = I^S((1+z)ν)/(1+z)³`; and if `I^S` is integrable on `(0, ∞)`, the bolometric surface
brightnesses `𝓑 = ∫₀^∞ I_ν dν` satisfy `𝓑_O = 𝓑_S/(1+z)⁴`.

Sources: R. C. Tolman, "On the estimation of distances in a curved universe with a non-static
line element", Proc. Natl. Acad. Sci. 16 (1930), 511–520,
https://doi.org/10.1073/pnas.16.7.511; G. F. R. Ellis, R. Maartens and M. A. H. MacCallum,
*Relativistic Cosmology*, Cambridge University Press, 2012, ISBN 978-0-521-38115-4. -/
public theorem_wanted tolman_surface_brightness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (hP cL : ℝ) (hhP : 0 < hP) (hcL : 0 < cL)
    (f : TangentBundle I M → ℝ)
    (hLiouville : ∀ (c : ℝ → TangentBundle I M) (a b : ℝ), a ≤ b →
      S.IsGeodesicVelocityCurveOn c (Icc a b) →
      (∀ t ∈ Icc a b, S.IsFutureNull (c t).proj (c t).snd) → f (c a) = f (c b))
    (c : ℝ → TangentBundle I M) (lS lO : ℝ) (hl : lS < lO)
    (hgeo : S.IsGeodesicVelocityCurveOn c (Icc lS lO))
    (hnull : ∀ t ∈ Icc lS lO, S.IsFutureNull (c t).proj (c t).snd)
    (uS : TangentSpace I (c lS).proj) (uO : TangentSpace I (c lO).proj)
    (huS : S.g _ uS uS = -1 ∧ S.IsFutureTimelike _ uS)
    (huO : S.g _ uO uO = -1 ∧ S.IsFutureTimelike _ uO) :
    let ES := -S.g _ uS (c lS).snd
    let EO := -S.g _ uO (c lO).snd
    let z := ES / EO - 1
    let IS := fun ν : ℝ =>
      hP ^ 4 * ν ^ 3 / cL ^ 2 * f ⟨(c lS).proj, (hP * ν / ES) • (c lS).snd⟩
    let IO := fun ν : ℝ =>
      hP ^ 4 * ν ^ 3 / cL ^ 2 * f ⟨(c lO).proj, (hP * ν / EO) • (c lO).snd⟩
    (∀ ν : ℝ, 0 < ν → IO ν / ν ^ 3 = IS ((1 + z) * ν) / ((1 + z) * ν) ^ 3) ∧
    (∀ ν : ℝ, 0 < ν → IO ν = IS ((1 + z) * ν) / (1 + z) ^ 3) ∧
    (IntegrableOn IS (Ioi 0) →
      ∫ ν in Ioi 0, IO ν = (∫ ν in Ioi 0, IS ν) / (1 + z) ^ 4)

end WantedExt.Physics.Cosmology
