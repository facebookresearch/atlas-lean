/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.BlackHoles.Common
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Hawking's black hole rigidity theorem

Part (a) is stated for a `bhStationaryBlackHole` (stationary Killing field `T = ∂₀`); part (b)
for a smooth vacuum metric near a regular bifurcate non-expanding horizon.
-/

@[expose] public section

open Set Filter Topology Matrix Real
open scoped ContDiff

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- `{Φ = 0} ∩ U` is a non-expanding, shear-free null hypersurface: a null hypersurface
(`bhIsNullHypersurface`) whose null second fundamental form vanishes, i.e.
`∇ᵢ∇ⱼΦ Xⁱ Yʲ = 0` for all `X`, `Y` tangent to it (`Xⁱ ∂ᵢΦ = Yⁱ ∂ᵢΦ = 0`). The expansion and the
shear of its null generators are the trace and the trace-free part of this form. -/
def bhIsNonExpandingNullHypersurface (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (U : Set (Fin 4 → ℝ)) (Φ : (Fin 4 → ℝ) → ℝ) : Prop :=
  bhIsNullHypersurface g U Φ ∧ ∀ x ∈ U, Φ x = 0 → ∀ X Y : Fin 4 → ℝ,
    ∑ i, X i * bhCoordPartial Φ x i = 0 → ∑ i, Y i * bhCoordPartial Φ x i = 0 →
      ∑ i, ∑ j, bhCoordHessian g Φ x i j * X i * Y j = 0

/-- **Hawking's rigidity theorem (Hawking 1972; Chruściel 1997; Alexakis–Ionescu–Klainerman
2010).**

(a) Let `B` be a stationary asymptotically flat black hole (`bhStationaryBlackHole`, with
complete Killing field `T = ∂₀`, globally hyperbolic domain of outer communications `D` and
future event horizon `H = ∂D ∩ U = {Φ = 0} ∩ U` with compact cross-sections), vacuum
(`Ric(g) = 0`) and real-analytic, with `H` a smooth null hypersurface to which `T` is tangent.
If `T` is not everywhere normal to `H` (some point of `H` has `g(T, T) ≠ 0`), there are a
constant `Ω_H ≠ 0` and a Killing field `Φ_rot` on `closure D ∩ U`, not identically zero,
commuting with `T` and generating a `2π`-periodic action, such that `H` is a Killing horizon of
`K = T + Ω_H Φ_rot`: the spacetime is stationary and axisymmetric. If `T` is normal to `H`, then
`H` is a Killing horizon of `T`.

(b) Let `g` be a smooth vacuum metric on an open set `O` containing a regular bifurcate
non-expanding horizon: two non-expanding shear-free null hypersurfaces `H± = {Φ± = 0}`
meeting transversally (`dΦ₊`, `dΦ₋` independent) along a non-empty compact surface `S`. Then
on a neighbourhood `O'` of `S` there is a Killing field `K`, not identically zero, normal to
`H±` (tangent to their null generators) and vanishing on `S`. If moreover `T` is a Killing
field on `O` tangent to `H±` and not identically zero on `S`, then `[T, K] = 0` and there are a
constant `λ` and a rotational Killing field `Z` on `O'` commuting with `T`, with `T = Z + λK`,
`Z` tangent to `S` and generating a periodic action on `S`.

The perturbative global rigidity statement of Alexakis–Ionescu–Klainerman near Kerr, phrased
through the Mars–Simon tensor, is not part of this module.

Sources: S. W. Hawking, Black holes in general relativity, Comm. Math. Phys. 25 (1972),
152–166; S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, 1973,
§9.3; P. T. Chruściel, On rigidity of analytic black holes, Comm. Math. Phys. 189 (1997), 1–7;
S. Alexakis, A. D. Ionescu and S. Klainerman, Hawking's local rigidity theorem without
analyticity, Geom. Funct. Anal. 20 (2010), 845–869. -/
public theorem_wanted hawking_black_hole_rigidity
    (B : bhStationaryBlackHole) (hvac : ∀ x ∈ B.U, ∀ i j, bhCoordRicci B.g x i j = 0)
    (hana : ∀ i j, AnalyticOnNhd ℝ (fun x => B.g x i j) B.U)
    (hHc : IsConnected (frontier B.D ∩ B.U))
    (Φ : (Fin 4 → ℝ) → ℝ) (hH : frontier B.D ∩ B.U = {x ∈ B.U | Φ x = 0})
    (hnull : bhIsNullHypersurface B.g B.U Φ)
    (htan : ∀ x ∈ B.U, Φ x = 0 → bhCoordPartial Φ x 0 = 0)
    (O : Set (Fin 4 → ℝ)) (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hg : bhIsSmoothLorentzianOn g O) (hvacO : ∀ x ∈ O, ∀ i j, bhCoordRicci g x i j = 0)
    (Φp Φm : (Fin 4 → ℝ) → ℝ) (hp : bhIsNonExpandingNullHypersurface g O Φp)
    (hm : bhIsNonExpandingNullHypersurface g O Φm)
    (hS : IsCompact {x ∈ O | Φp x = 0 ∧ Φm x = 0})
    (hSne : {x ∈ O | Φp x = 0 ∧ Φm x = 0}.Nonempty)
    (hS2 : Nonempty ({x ∈ O | Φp x = 0 ∧ Φm x = 0} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (htrans : ∀ x ∈ O, Φp x = 0 → Φm x = 0 → LinearIndependent ℝ ![bhGrad Φp x, bhGrad Φm x]) :
    let T : (Fin 4 → ℝ) → Fin 4 → ℝ := fun _ => Pi.single 0 1
    let Dbar := closure B.D ∩ B.U
    let S := {x ∈ O | Φp x = 0 ∧ Φm x = 0}
    ((∃ x ∈ B.U, Φ x = 0 ∧ bhMetricPair (B.g x) (T x) (T x) ≠ 0) →
      ∃ (ΩH : ℝ) (Φrot : (Fin 4 → ℝ) → Fin 4 → ℝ), ΩH ≠ 0 ∧
        (∀ i, ContDiffOn ℝ ∞ (fun x => Φrot x i) B.U) ∧
        bhIsKillingFieldOn B.g Φrot Dbar ∧ (∃ x ∈ Dbar, Φrot x ≠ 0) ∧
        (∀ x ∈ Dbar, bhLieBracket T Φrot x = 0) ∧ bhIsPeriodicFlowOn Φrot Dbar (2 * π) ∧
        bhIsKillingHorizon B.g Dbar (fun x => T x + ΩH • Φrot x) Φ) ∧
    ((∀ x ∈ B.U, Φ x = 0 → bhMetricPair (B.g x) (T x) (T x) = 0) →
      bhIsKillingHorizon B.g B.U T Φ) ∧
    ∃ O' : Set (Fin 4 → ℝ), IsOpen O' ∧ S ⊆ O' ∧ O' ⊆ O ∧
      ∃ K : (Fin 4 → ℝ) → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => K x i) O') ∧
        bhIsKillingFieldOn g K O' ∧ (∃ x ∈ O', K x ≠ 0) ∧ (∀ x ∈ S, K x = 0) ∧
        (∀ x ∈ O', ∀ Ψ ∈ ({Φp, Φm} : Set ((Fin 4 → ℝ) → ℝ)), Ψ x = 0 →
          ∃ c : ℝ, K x = c • ((g x)⁻¹ *ᵥ bhGrad Ψ x)) ∧
        ∀ T' : (Fin 4 → ℝ) → Fin 4 → ℝ, (∀ i, ContDiffOn ℝ ∞ (fun x => T' x i) O) →
          bhIsKillingFieldOn g T' O →
          (∀ x ∈ O, Φp x = 0 → ∑ i, T' x i * bhCoordPartial Φp x i = 0) →
          (∀ x ∈ O, Φm x = 0 → ∑ i, T' x i * bhCoordPartial Φm x i = 0) →
          (∃ x ∈ S, T' x ≠ 0) →
          (∀ x ∈ O', bhLieBracket T' K x = 0) ∧
          ∃ (lam : ℝ) (Z : (Fin 4 → ℝ) → Fin 4 → ℝ) (p : ℝ), 0 < p ∧
            bhIsKillingFieldOn g Z O' ∧ (∀ x ∈ O', bhLieBracket T' Z x = 0) ∧
            (∀ x ∈ O', T' x = Z x + lam • K x) ∧ bhIsPeriodicFlowOn Z S p

end WantedExt.Physics.BlackHoles
