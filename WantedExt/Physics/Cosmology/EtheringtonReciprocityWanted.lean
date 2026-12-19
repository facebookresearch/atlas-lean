/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Etherington's distance-duality (reciprocity) theorem -/

open Bundle Set
open scoped Manifold ContDiff

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- **Jacobi fields along a curve, weak form.** `(J, J')` is a Jacobi field along the velocity
curve `c` on `s` (`J' = D J/dλ`, `D J'/dλ = -R(J, c')c'`, the geodesic deviation equation with
`R(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_{[X, Y]}`) when for every `t ∈ s` and every vector field `W`
differentiable at the base point, within `s`:
`d/dλ g(J, W) = g(J', W) + g(J, ∇_{c'} W)` and
`d/dλ g(J', W) = -g(R(J, c')c', W) + g(J', ∇_{c'} W)`. -/
def cosmoJacobiFieldOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M)
    (J J' : (t : ℝ) → TangentSpace I (c t).proj) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, ∀ W : (x : M) → TangentSpace I x, MDiffAt (T% W) (c t).proj →
    HasDerivWithinAt (fun r ↦ S.g (c r).proj (J r) (W (c r).proj))
      (S.g (c t).proj (J' t) (W (c t).proj) +
        S.g (c t).proj (J t) (S.connection W (c t).proj (c t).snd)) s t ∧
    HasDerivWithinAt (fun r ↦ S.g (c r).proj (J' r) (W (c r).proj))
      (-S.g (c t).proj
          (S.connection.extendCurvature (c t).proj (J t) (c t).snd (c t).snd)
          (W (c t).proj) +
        S.g (c t).proj (J' t) (S.connection W (c t).proj (c t).snd)) s t

end WantedExt.Physics.Cosmology

end

end

namespace WantedExt.Physics.Cosmology

/-- **Etherington's reciprocity theorem.** Let `(M, g)` be a four-dimensional time-oriented
spacetime (`c = 1`), `γ` a future null geodesic with affine parameter `λ ∈ [λ_S, λ_O]` and tangent
`k` from a source event (four-velocity `u_S`) to an observer event (four-velocity `u_O`),
`E_X = -g(u_X, k)` and `1 + z = E_S/E_O`. The observer area distance is computed from the bundle
of rays converging at the observer: Jacobi fields `J₁, J₂` (`cosmoJacobiFieldOn`) with
`Jₐ(λ_O) = 0` and `J'ₐ(λ_O)` orthonormal, orthogonal to `k` and `u_O` (solid angle
`dΩ_O = d²ω/E_O²`); the source cross-section is `√Gram_O`, `Gram_O = det (g(Jₐ, J_b))(λ_S)`
(independent of `u_S`, since the `Jₐ` stay orthogonal to `k`), so
`r_O = E_O Gram_O^{1/4}` (`dA_S = r_O² dΩ_O`). Symmetrically the source area distance
`r_S = E_S Gram_S^{1/4}` uses Jacobi fields vanishing at `λ_S` with `J'ₐ(λ_S)` orthonormal and
orthogonal to `k`, `u_S`, and `Gram_S = det (g(Jₐ, J_b))(λ_O)`.

Then `r_S = (1 + z) r_O`. If moreover `r_O > 0` (no conjugate points) and the received
bolometric flux of an isotropic source of luminosity `L` is `𝓕 = L / (4π r_S² (1 + z)²)`
(photon-number conservation, energy redshift and time dilation), then the luminosity distance
`d_L = √(L/(4π𝓕))` equals `(1 + z)² d_A`, `d_A = r_O`.

Sources: I. M. H. Etherington, "On the definition of distance in general relativity", Phil.
Mag. (7) 15 (1933), 761–773, republished in Gen. Rel. Grav. 39 (2007), 1055–1067, with an
editor's note by G. F. R. Ellis, 1047–1052, https://doi.org/10.1007/s10714-006-0355-5;
G. F. R. Ellis, "Relativistic cosmology", Gen. Rel. Grav. 41 (2009), 581–660,
https://doi.org/10.1007/s10714-009-0760-7. -/
public theorem_wanted etherington_reciprocity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (hdim : Module.finrank ℝ E = 4)
    (c : ℝ → TangentBundle I M) (lS lO : ℝ) (hl : lS < lO)
    (hgeo : S.IsGeodesicVelocityCurveOn c (Icc lS lO))
    (hnull : ∀ t ∈ Icc lS lO, S.IsFutureNull (c t).proj (c t).snd)
    (uS : TangentSpace I (c lS).proj) (uO : TangentSpace I (c lO).proj)
    (huS : S.g _ uS uS = -1 ∧ S.IsFutureTimelike _ uS)
    (huO : S.g _ uO uO = -1 ∧ S.IsFutureTimelike _ uO)
    (JO JO' JS JS' : Fin 2 → (t : ℝ) → TangentSpace I (c t).proj)
    (hJO : ∀ a, cosmoJacobiFieldOn S c (JO a) (JO' a) (Icc lS lO) ∧ JO a lO = 0 ∧
      S.g _ (JO' a lO) (c lO).snd = 0 ∧ S.g _ (JO' a lO) uO = 0)
    (hJOn : ∀ a b, S.g _ (JO' a lO) (JO' b lO) = if a = b then 1 else 0)
    (hJS : ∀ a, cosmoJacobiFieldOn S c (JS a) (JS' a) (Icc lS lO) ∧ JS a lS = 0 ∧
      S.g _ (JS' a lS) (c lS).snd = 0 ∧ S.g _ (JS' a lS) uS = 0)
    (hJSn : ∀ a b, S.g _ (JS' a lS) (JS' b lS) = if a = b then 1 else 0) :
    let EO := -S.g _ uO (c lO).snd
    let ES := -S.g _ uS (c lS).snd
    let z := ES / EO - 1
    let GramO := (Matrix.of fun a b : Fin 2 => S.g _ (JO a lS) (JO b lS)).det
    let GramS := (Matrix.of fun a b : Fin 2 => S.g _ (JS a lO) (JS b lO)).det
    let rO := EO * Real.sqrt (Real.sqrt GramO)
    let rS := ES * Real.sqrt (Real.sqrt GramS)
    rS = (1 + z) * rO ∧
      (0 < rO → ∀ L 𝓕 : ℝ, 0 < L → 𝓕 = L / (4 * Real.pi * rS ^ 2 * (1 + z) ^ 2) →
        Real.sqrt (L / (4 * Real.pi * 𝓕)) = (1 + z) ^ 2 * rO)

end WantedExt.Physics.Cosmology
