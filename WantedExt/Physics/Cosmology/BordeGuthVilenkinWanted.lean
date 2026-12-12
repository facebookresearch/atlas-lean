/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The Borde–Guth–Vilenkin past incompleteness theorem -/

open Bundle Set
open scoped Manifold ContDiff

namespace WantedExt.Physics.Cosmology

/-- **Borde–Guth–Vilenkin theorem.** Let `(M, g)` be a time-oriented Lorentzian manifold
(`c = 1`) with a unit future timelike vector field `u` (the comoving congruence); no field
equations or energy conditions are assumed. For a unit future timelike geodesic `γ` with
proper time `τ` and velocity `v`, let `γ_rel = -g(u, v)`, assumed `> 1`, let
`F(γ) = ½ ln ((γ + 1)/(γ - 1))`, and let `H(τ) = -(γ_rel² - 1)⁻¹ dγ_rel/dτ` (which equals
`d/dτ F(γ_rel(τ))`, and `ȧ/a` in FLRW with `u` comoving). For a future null geodesic with affine
parameter `λ`, tangent `k` and `E = -g(u, k) > 0`, let `H(λ) = d/dλ (1/E)`.

(a) If `γ` is timelike on `[τᵢ, τ_f]` and `H_av = (τ_f - τᵢ)⁻¹ ∫ H dτ > 0`, then
`τ_f - τᵢ ≤ F(γ_rel(τ_f))/H_av`. (b) If `γ` is null on `[λᵢ, λ_f]` with `E(λ_f) = 1` and
`H_av = (λ_f - λᵢ)⁻¹ ∫ H dλ > 0`, then `λ_f - λᵢ ≤ 1/H_av`. (c) Hence no timelike or null
geodesic defined on the whole past half-line `(-∞, τ_f]` has `H_av ≥ H_min > 0` over every
interval ending at `τ_f`: such geodesics are past incomplete. (`γ_rel` and `E` are assumed
`C¹` along the curve.)

Source: A. Borde, A. H. Guth and A. Vilenkin, "Inflationary spacetimes are incomplete in past
directions", Phys. Rev. Lett. 90 (2003), 151301,
https://doi.org/10.1103/PhysRevLett.90.151301. -/
public theorem_wanted borde_guth_vilenkin_incompleteness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (u : (x : M) → TangentSpace I x)
    (hu : ∀ x, S.g x (u x) (u x) = -1 ∧ S.IsFutureTimelike x (u x)) :
    let γrel := fun (c : ℝ → TangentBundle I M) (τ : ℝ) =>
      -S.g (c τ).proj (u (c τ).proj) (c τ).snd
    let Fb := fun r : ℝ => Real.log ((r + 1) / (r - 1)) / 2
    let TL := fun (c : ℝ → TangentBundle I M) (s : Set ℝ) =>
      S.IsGeodesicVelocityCurveOn c s ∧ ContDiffOn ℝ 1 (γrel c) s ∧
        ∀ τ ∈ s, S.g (c τ).proj (c τ).snd (c τ).snd = -1 ∧
          S.IsFutureTimelike (c τ).proj (c τ).snd ∧ 1 < γrel c τ
    let NL := fun (c : ℝ → TangentBundle I M) (s : Set ℝ) =>
      S.IsGeodesicVelocityCurveOn c s ∧ ContDiffOn ℝ 1 (γrel c) s ∧
        ∀ τ ∈ s, S.IsFutureNull (c τ).proj (c τ).snd
    let HavT := fun (c : ℝ → TangentBundle I M) (a b : ℝ) =>
      (∫ τ in a..b, -(deriv (γrel c) τ / (γrel c τ ^ 2 - 1))) / (b - a)
    let HavN := fun (c : ℝ → TangentBundle I M) (a b : ℝ) =>
      (∫ τ in a..b, deriv (fun s => 1 / γrel c s) τ) / (b - a)
    (∀ (c : ℝ → TangentBundle I M) (τi τf : ℝ), τi < τf → TL c (Icc τi τf) →
      0 < HavT c τi τf → τf - τi ≤ Fb (γrel c τf) / HavT c τi τf) ∧
    (∀ (c : ℝ → TangentBundle I M) (li lf : ℝ), li < lf → NL c (Icc li lf) →
      γrel c lf = 1 → 0 < HavN c li lf → lf - li ≤ 1 / HavN c li lf) ∧
    (∀ (c : ℝ → TangentBundle I M) (τf Hmin : ℝ), 0 < Hmin →
      ¬ (TL c (Iic τf) ∧ ∀ τi < τf, Hmin ≤ HavT c τi τf)) ∧
    (∀ (c : ℝ → TangentBundle I M) (lf Hmin : ℝ), 0 < Hmin →
      ¬ (NL c (Iic lf) ∧ γrel c lf = 1 ∧ ∀ li < lf, Hmin ≤ HavN c li lf))

end WantedExt.Physics.Cosmology
