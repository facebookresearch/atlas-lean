/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.Cosmology.Common
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The Ehlers–Geren–Sachs isotropy theorem -/

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace WantedExt.Physics.Cosmology

/-- **Ehlers–Geren–Sachs theorem.** Let `(M, g)` be a four-dimensional spacetime (signature
`(-,+,+,+)`, units `c = 8πG = 1`), `Λ ∈ ℝ`, and `U ⊆ M` open and connected, carrying a smooth
unit future timelike field `u`. Freely streaming radiation has distribution function
`f(x, p) = F(x, E)` depending on the momentum only through the energy `E = -g(u, p)`
(hypothesis (i)), with `F ≥ 0` smooth; the Liouville–Vlasov equation says that `F(x, E)` is
constant along every future null geodesic in `U` (affinely parametrized, momentum = velocity).
Then `ρ_rad = 4π ∫₀^∞ F(x, E) E³ dE` and, integrating `f pₐp_b` over the null shell
(`dπ = E dE dΩ`), `T^rad = ρ_rad (4/3 u u + g/3)`; with dust `T^m = ρ_m u u`, `ρ_m ≥ 0`, the
Einstein equation `G + Λg = T^rad + T^m` reads, in trace-reversed form,
`Ric(v, w) = (ρ_m + 4/3 ρ_rad) g(u, v) g(u, w) + (ρ_rad/3 + ρ_m/2 + Λ) g(v, w)`.
Assume (ii) `0 < ρ_rad < ∞`, (iii) `∇_u u = 0`, (iv) `θ = tr (v ↦ ∇_v u) > 0` on `U`.

Then on `U`, with `P v = v + g(u, v) u` and `h(v, w) = g(v, w) + g(u, v) g(u, w)`:
the shear `σ(v, w) = ½(g(∇_{Pv} u, Pw) + g(∇_{Pw} u, Pv)) - θ/3 h(v, w)` and the vorticity
`ω(v, w) = ½(g(∇_{Pv} u, Pw) - g(∇_{Pw} u, Pv))` vanish; `θ`, `ρ_rad` and `ρ_m` have zero
derivative in every direction orthogonal to `u`; and every point of `U` has a neighbourhood `V`
with a smooth injective map `φ : V → ℝ⁴` onto an open set pulling back the FLRW metric
`-dt² + a(t)² (1 + K|x|²/4)⁻² |dx|²` (`cosmoFLRWMetric a K`, spatial curvature `K`) to `g` and
sending `u` to `∂_t`. FLRW metrics are conformally flat, so the local isometry also gives the
vanishing of the Weyl tensor.

Sources: J. Ehlers, P. Geren and R. K. Sachs, "Isotropic solutions of the Einstein–Liouville
equations", J. Math. Phys. 9 (1968), 1344–1349, https://doi.org/10.1063/1.1664720;
G. F. R. Ellis, R. Maartens and M. A. H. MacCallum, *Relativistic Cosmology*, Cambridge
University Press, 2012, ISBN 978-0-521-38115-4. -/
public theorem_wanted ehlers_geren_sachs_isotropy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (hdim : Module.finrank ℝ E = 4) (Λ : ℝ)
    (U : Set M) (hU : IsOpen U) (hUc : IsConnected U)
    (u : (x : M) → TangentSpace I x) (hu : CMDiff[U] ∞ (T% u))
    (hunit : ∀ x ∈ U, S.g x (u x) (u x) = -1)
    (hfut : ∀ x ∈ U, S.IsFutureTimelike x (u x))
    (F : M → ℝ → ℝ)
    (hF : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun q : M × ℝ => F q.1 q.2) (U ×ˢ Ioi 0))
    (hF0 : ∀ x ∈ U, ∀ e : ℝ, 0 < e → 0 ≤ F x e)
    (hLiouville : ∀ (c : ℝ → TangentBundle I M) (a b : ℝ), a ≤ b →
      S.IsGeodesicVelocityCurveOn c (Icc a b) →
      (∀ t ∈ Icc a b, (c t).proj ∈ U ∧ S.IsFutureNull (c t).proj (c t).snd) →
      F (c a).proj (-S.g (c a).proj (u (c a).proj) (c a).snd) =
        F (c b).proj (-S.g (c b).proj (u (c b).proj) (c b).snd))
    (ρr ρm : M → ℝ)
    (hint : ∀ x ∈ U, IntegrableOn (fun e => F x e * e ^ 3) (Ioi 0))
    (hρr : ∀ x ∈ U, ρr x = 4 * Real.pi * ∫ e in Ioi 0, F x e * e ^ 3)
    (hρrpos : ∀ x ∈ U, 0 < ρr x)
    (hρm : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ρm U) (hρm0 : ∀ x ∈ U, 0 ≤ ρm x)
    (hEinstein : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      S.ricci x v w = (ρm x + 4 / 3 * ρr x) * S.g x (u x) v * S.g x (u x) w +
        (ρr x / 3 + ρm x / 2 + Λ) * S.g x v w)
    (hacc : ∀ x ∈ U, S.connection u x (u x) = 0)
    (hθ : ∀ x ∈ U,
      0 < LinearMap.trace ℝ (TangentSpace I x) (S.connection u x).toLinearMap) :
    let θ := fun x : M => LinearMap.trace ℝ (TangentSpace I x) (S.connection u x).toLinearMap
    let P := fun (x : M) (v : TangentSpace I x) => v + S.g x (u x) v • u x
    let h := fun (x : M) (v w : TangentSpace I x) => S.g x v w + S.g x (u x) v * S.g x (u x) w
    let σ := fun (x : M) (v w : TangentSpace I x) =>
      (S.g x (S.connection u x (P x v)) (P x w) + S.g x (S.connection u x (P x w)) (P x v)) / 2 -
        θ x / 3 * h x v w
    let vort := fun (x : M) (v w : TangentSpace I x) =>
      (S.g x (S.connection u x (P x v)) (P x w) - S.g x (S.connection u x (P x w)) (P x v)) / 2
    (∀ x ∈ U, ∀ v w : TangentSpace I x, σ x v w = 0 ∧ vort x v w = 0) ∧
    (∀ x ∈ U, ∀ v : TangentSpace I x, S.g x (u x) v = 0 →
      mfderiv I 𝓘(ℝ, ℝ) θ x v = 0 ∧ mfderiv I 𝓘(ℝ, ℝ) ρr x v = 0 ∧
        mfderiv I 𝓘(ℝ, ℝ) ρm x v = 0) ∧
    (∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∃ (φ : M → Fin 4 → ℝ) (a : ℝ → ℝ) (K : ℝ),
      ContMDiffOn I 𝓘(ℝ, Fin 4 → ℝ) ∞ φ V ∧ InjOn φ V ∧ IsOpen (φ '' V) ∧
      ContDiff ℝ ∞ a ∧
      (∀ y ∈ V, 0 < a (φ y 0) ∧ 0 < 1 + K / 4 * ∑ i : Fin 3, φ y i.succ ^ 2) ∧
      (∀ y ∈ V, ∀ v w : TangentSpace I y,
        S.g y v w = cosmoMatForm (cosmoFLRWMetric a K (φ y))
          (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ y v) (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ y w)) ∧
      ∀ y ∈ V, (mfderiv I 𝓘(ℝ, Fin 4 → ℝ) φ y (u y) : Fin 4 → ℝ) = Pi.single 0 1)

end WantedExt.Physics.Cosmology
