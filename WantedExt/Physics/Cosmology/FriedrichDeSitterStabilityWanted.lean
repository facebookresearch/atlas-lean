/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.Cosmology.Common
public import MathlibExt.Geometry.Manifold.Lorentzian.Causal
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Friedrich's global nonlinear stability of de Sitter spacetime -/

open Bundle Set Filter Matrix
open scoped Manifold ContDiff Topology

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- The inversion `y ↦ y / |y|²` of `ℝ³ ∖ {0}`, the transition map between the stereographic
charts of `S³` from the two poles. -/
def cosmoInversion (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (∑ i, y i ^ 2)⁻¹ • y

/-- The round metric of the de Sitter slice of radius `√(3/Λ)` in stereographic coordinates:
`(3/Λ) · 4 (1 + |y|²)⁻² δ`. -/
def cosmoRoundMetric (Λ : ℝ) (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun _ => 3 / Λ * (4 / (1 + ∑ i, y i ^ 2) ^ 2)

/-- Two stereographic coordinate expressions `T_N`, `T_S` of one covariant 2-tensor on `S³`
agree on the overlap: `T_S(y) = J(y)ᵀ T_N(y/|y|²) J(y)` for `y ≠ 0`, `J` the Jacobian of
`cosmoInversion`. -/
def cosmoStereoCompatible (TN TS : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ y : Fin 3 → ℝ, y ≠ 0 →
    TS y = (cosmoJacobian cosmoInversion y)ᵀ * TN (cosmoInversion y) *
      cosmoJacobian cosmoInversion y

end WantedExt.Physics.Cosmology

end

end

namespace WantedExt.Physics.Cosmology

/-- **Friedrich's theorem.** Vacuum with `Λ > 0`, `Ric(g) = Λ g`, four dimensions. De Sitter
spacetime `ℝ × S³`, `-dt² + (3/Λ) cosh² (√(Λ/3) t) h_{S³}`, induces at `t = 0` the data
`((3/Λ) h_{S³}, 0)`. Tensor fields on `S³` are given in the two stereographic charts `ℝ³`
(north and south), related by `cosmoStereoCompatible`; the round metric of radius `√(3/Λ)` is
`cosmoRoundMetric Λ` in both charts. The vacuum constraints are `R(h) + (tr k)² - |k|² = 2Λ`
and `div k - d tr k = 0` (`cosmoHamiltonianConstraint` with `φ = 0`, `V ≡ Λ`;
`cosmoMomentumConstraint`).

There are `kₛ` and `ε > 0` such that every smooth solution `(h, k)` of the vacuum constraints on
`S³` whose chart components are `ε`-close in `Cᵏ` to the de Sitter data has a development
`(M, g)`: a spacetime with `Ric = Λ g` containing a Cauchy hypersurface, the image of
embeddings `ι_N`, `ι_S` of the two charts glued by the inversion, on which `g` induces `h` and,
with the future unit normal `n`, the second fundamental form `k(X, Y) = g(∇_X n, Y)`. It is
future and past causally (timelike and null) geodesically complete, and asymptotically simple:
there are a smooth Lorentzian manifold `(M̃, g̃)`, an open embedding `j : M → M̃` and a smooth
`Θ` with `j(M) = {Θ > 0}` and `j^* g̃ = Θ² g`, such that `∂ j(M) ∩ {Θ = 0} = ℐ⁺ ∪ ℐ⁻`, two
disjoint compact sets on which `dΘ ≠ 0` and whose tangent spaces `ker dΘ` are spacelike; every
future (past) inextendible null geodesic of `g` has a future (past) endpoint on `ℐ⁺` (`ℐ⁻`).
The source further shows `ℐ± ≅ S³`. `Cᵏ` closeness of the chart components controls the
Sobolev norm on `S³` (the closed unit balls of the two charts cover `S³`).

Source: H. Friedrich, "On the existence of n-geodesically complete or future complete
solutions of Einstein's field equations with smooth asymptotic structure", Comm. Math. Phys.
107 (1986), 587–609, https://doi.org/10.1007/BF01205488, main theorems. -/
public theorem_wanted friedrich_de_sitter_stability (Λ : ℝ) (hΛ : 0 < Λ) :
    ∃ kₛ : ℕ, ∃ ε > 0, ∀ hN kN hS kS : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContDiff ℝ ∞ (fun y => hN y i j) ∧ ContDiff ℝ ∞ (fun y => kN y i j) ∧
        ContDiff ℝ ∞ (fun y => hS y i j) ∧ ContDiff ℝ ∞ (fun y => kS y i j)) →
      (∀ y, (hN y).PosDef ∧ (hS y).PosDef ∧ (kN y).transpose = kN y ∧
        (kS y).transpose = kS y) →
      cosmoStereoCompatible hN hS → cosmoStereoCompatible kN kS →
      cosmoHamiltonianConstraint hN kN (fun _ => 0) (fun _ => 0) (fun _ => Λ) →
      cosmoHamiltonianConstraint hS kS (fun _ => 0) (fun _ => 0) (fun _ => Λ) →
      cosmoMomentumConstraint hN kN (fun _ => 0) (fun _ => 0) →
      cosmoMomentumConstraint hS kS (fun _ => 0) (fun _ => 0) →
      (∀ i j, cosmoCkClose kₛ ε (fun y => hN y i j) (fun y => cosmoRoundMetric Λ y i j) ∧
        cosmoCkClose kₛ ε (fun y => hS y i j) (fun y => cosmoRoundMetric Λ y i j) ∧
        cosmoCkClose kₛ ε (fun y => kN y i j) (fun _ => 0) ∧
        cosmoCkClose kₛ ε (fun y => kS y i j) (fun _ => 0)) →
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (Fin 4 → ℝ) M)
        (_ : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ M) (S : Lorentzian.Spacetime 𝓘(ℝ, Fin 4 → ℝ) M)
        (ιN ιS : (Fin 3 → ℝ) → M) (n : (x : M) → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
        (∀ x v w, S.ricci x v w = Λ * S.g x v w) ∧
        ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ ιN ∧
        ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ ιS ∧
        Function.Injective ιN ∧ Function.Injective ιS ∧
        (∀ y : Fin 3 → ℝ, y ≠ 0 → ιS y = ιN (cosmoInversion y)) ∧
        S.IsCauchyHypersurface (range ιN ∪ range ιS) ∧
        ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
          (fun x => TotalSpace.mk' (Fin 4 → ℝ) x (n x)) ∧
        (∀ (ι : (Fin 3 → ℝ) → M) (hh kk : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
          (ι = ιN ∧ hh = hN ∧ kk = kN) ∨ (ι = ιS ∧ hh = hS ∧ kk = kS) → ∀ y,
          S.IsFutureTimelike (ι y) (n (ι y)) ∧ S.g (ι y) (n (ι y)) (n (ι y)) = -1 ∧
          ∀ i j : Fin 3,
            S.g (ι y) (n (ι y))
              (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ι y (Pi.single i 1)) = 0 ∧
            S.g (ι y) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ι y (Pi.single i 1))
              (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ι y (Pi.single j 1)) = hh y i j ∧
            S.g (ι y)
              (S.connection n (ι y)
                (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ι y (Pi.single i 1)))
              (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ι y (Pi.single j 1)) = kk y i j) ∧
        (∀ (p : M) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p), S.IsCausal p v →
          (∃ c : ℝ → TangentBundle 𝓘(ℝ, Fin 4 → ℝ) M, c 0 = ⟨p, v⟩ ∧
            S.IsGeodesicVelocityCurveOn c (Ici 0)) ∧
          ∃ c : ℝ → TangentBundle 𝓘(ℝ, Fin 4 → ℝ) M, c 0 = ⟨p, v⟩ ∧
            S.IsGeodesicVelocityCurveOn c (Iic 0)) ∧
        ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (Fin 4 → ℝ) N)
          (_ : IsManifold 𝓘(ℝ, Fin 4 → ℝ) ∞ N)
          (G : Lorentzian.LorentzianMetric 𝓘(ℝ, Fin 4 → ℝ) N) (j : M → N) (Θ : N → ℝ)
          (Zp Zm : Set N),
          ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞ j ∧ Topology.IsOpenEmbedding j ∧
          ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) ∞ Θ ∧ range j = {q | 0 < Θ q} ∧
          (∀ x v w, G.g (j x) (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) j x v)
            (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) j x w) = Θ (j x) ^ 2 * S.g x v w) ∧
          IsCompact Zp ∧ IsCompact Zm ∧ Disjoint Zp Zm ∧
          Zp ∪ Zm = closure (range j) ∩ {q | Θ q = 0} ∧
          (∀ q ∈ Zp ∪ Zm, mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) Θ q ≠ 0 ∧
            ∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) q, v ≠ 0 →
              mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, ℝ) Θ q v = 0 → 0 < G.g q v v) ∧
          (∀ (p : M) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) p), S.IsFutureNull p v →
            (∀ c : ℝ → TangentBundle 𝓘(ℝ, Fin 4 → ℝ) M, c 0 = ⟨p, v⟩ →
              S.IsGeodesicVelocityCurveOn c (Ici 0) →
              ∃ q ∈ Zp, Tendsto (fun s => j (c s).proj) atTop (𝓝 q)) ∧
            ∀ c : ℝ → TangentBundle 𝓘(ℝ, Fin 4 → ℝ) M, c 0 = ⟨p, v⟩ →
              S.IsGeodesicVelocityCurveOn c (Iic 0) →
              ∃ q ∈ Zm, Tendsto (fun s => j (c s).proj) atBot (𝓝 q))

end WantedExt.Physics.Cosmology
