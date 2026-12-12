/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.Cosmology.Common
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Compactness.Compact

/-! # Andersson–Moncrief future stability of the Milne universe -/

open Set Filter Real Matrix
open scoped Topology ContDiff

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- The open unit ball `B = {y : ∑ᵢ yᵢ² < 1}` of `ℝ³`, the Poincaré model of hyperbolic space. -/
def cosmoPoincareBall : Set (Fin 3 → ℝ) :=
  {y | ∑ i, y i ^ 2 < 1}

/-- The hyperbolic metric `γ = 36 (1 - |y|²)⁻² δ` on the Poincaré ball: sectional curvature
`-1/9`, so `Ric(γ) = -(2/9) γ`, the normalization `Ric(γ) = -(n-1)/n² γ` for `n = 3`. -/
def cosmoHypMetric (y : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal fun _ => 36 / (1 - ∑ i, y i ^ 2) ^ 2

/-- A field of `3 × 3` matrices (a covariant 2-tensor on `B`) is invariant under the maps in
`Γ`: `J_γ(y)ᵀ T(γ y) J_γ(y) = T(y)` for `γ ∈ Γ`, `y ∈ B`. -/
def cosmoIsDeckInvariant (Γ : Set ((Fin 3 → ℝ) → Fin 3 → ℝ))
    (T : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ γ ∈ Γ, ∀ y ∈ cosmoPoincareBall, (cosmoJacobian γ y)ᵀ * T (γ y) * cosmoJacobian γ y = T y

/-- `Γ` is a torsion-free cocompact lattice of isometries of `(B, γ)`, so that `B/Γ` is a closed
hyperbolic 3-manifold: `Γ` contains the identity and is closed under composition and inverses
(on `B`); its elements are smooth, map `B` into `B` and preserve `γ` (`cosmoIsDeckInvariant`);
the action on `B` is free (`γ y = y` for one `y ∈ B` forces `γ = id` on `B`) and properly
discontinuous (finitely many elements, up to equality on `B`, move a compact `K ⊆ B` to meet
itself); and some compact `F ⊆ B` has `Γ`-translates covering `B`. -/
def cosmoIsCocompactLattice (Γ : Set ((Fin 3 → ℝ) → Fin 3 → ℝ)) : Prop :=
  id ∈ Γ ∧ (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ ∘ γ' ∈ Γ) ∧
  (∀ γ ∈ Γ, ∃ γ' ∈ Γ, ∀ y ∈ cosmoPoincareBall, γ (γ' y) = y ∧ γ' (γ y) = y) ∧
  (∀ γ ∈ Γ, ContDiff ℝ ∞ γ ∧ MapsTo γ cosmoPoincareBall cosmoPoincareBall) ∧
  cosmoIsDeckInvariant Γ cosmoHypMetric ∧
  (∀ γ ∈ Γ, ∀ y ∈ cosmoPoincareBall, γ y = y → EqOn γ id cosmoPoincareBall) ∧
  (∀ K ⊆ cosmoPoincareBall, IsCompact K →
    ∃ L : Finset ((Fin 3 → ℝ) → Fin 3 → ℝ), ∀ γ ∈ Γ, (γ '' K ∩ K).Nonempty →
      ∃ γ' ∈ L, EqOn γ γ' cosmoPoincareBall) ∧
  ∃ F ⊆ cosmoPoincareBall, IsCompact F ∧ ∀ y ∈ cosmoPoincareBall, ∃ γ ∈ Γ, y ∈ γ '' F

end WantedExt.Physics.Cosmology

end

end

namespace WantedExt.Physics.Cosmology

/-- **Andersson–Moncrief theorem (`n = 3`).** Vacuum `Ric(g) = 0`. Let `Σ = B/Γ` be a closed
hyperbolic 3-manifold, `B` the Poincaré ball with `γ = 36(1 - |y|²)⁻² δ`
(`Ric(γ) = -(2/9) γ`) and `Γ` a cocompact torsion-free lattice of isometries
(`cosmoIsCocompactLattice`) with compact fundamental set `F`. Tensor fields on `Σ` are
`Γ`-invariant fields on `B`. The Lorentz cone `-dt² + (t²/9) γ` is flat; its slices have mean
curvature `τ = -3/t` (source convention), i.e. `tr k = -τ` for `k = ∇n`, and at `τ₀ < 0` it
induces `h = τ₀⁻² γ`, `k = -(3τ₀)⁻¹ γ`.

There are `kₛ` and `ε > 0` such that every smooth `Γ`-invariant vacuum constraint solution
`(h, k)` on `B` (`V = 0`, `φ = 0`) with constant mean curvature `tr_h k = -τ₀`, `h` positive
definite, `k` symmetric and `ε`-close in `Cᵏ` on `F` to the cone data has a development in
coordinates `(τ, y)`, `τ ∈ [τ₀, 0)`, `y ∈ B` (smooth near it), `Γ`-invariant, with zero shift,
solving `Ric = 0`, whose slices `{τ = const}` have mean curvature `tr k = -τ` (a global CMC
foliation), inducing the data at `τ₀`, future causally geodesically complete, and such that as
`τ ↑ 0`, uniformly on `F` (hence on `B` by invariance), `τ² g_{ij}(τ, y)` converges to a
`Γ`-invariant Riemannian metric `γ^∞` with `Ric(γ^∞) = -(2/9) γ^∞` (in dimension 3, a hyperbolic
metric: the deformation space of `γ`), and the rescaled trace-free second fundamental form
tends to zero: `τ⁻² |k - (tr k/3) h|²_h → 0`. The 2011 paper extends this to `n ≥ 3` and stable
negative Einstein metrics; `Cᵏ` closeness on the compact `F` controls the Sobolev norm.

Sources: L. Andersson and V. Moncrief, "Future complete vacuum spacetimes", in *The Einstein
Equations and the Large Scale Behavior of Gravitational Fields*, Birkhäuser, 2004,
https://doi.org/10.1007/978-3-0348-7953-8_8; L. Andersson and V. Moncrief, "Einstein spaces as
attractors for the Einstein flow", J. Differential Geom. 89 (2011), 1–47,
https://doi.org/10.4310/jdg/1324476750. -/
public theorem_wanted andersson_moncrief_milne_stability
    (Γ : Set ((Fin 3 → ℝ) → Fin 3 → ℝ)) (hΓ : cosmoIsCocompactLattice Γ)
    (F : Set (Fin 3 → ℝ)) (hF : F ⊆ cosmoPoincareBall) (hFc : IsCompact F)
    (hFcov : ∀ y ∈ cosmoPoincareBall, ∃ γ ∈ Γ, y ∈ γ '' F) (τ₀ : ℝ) (hτ₀ : τ₀ < 0) :
    ∃ kₛ : ℕ, ∃ ε > 0, ∀ h k : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun y => h y i j) cosmoPoincareBall ∧
        ContDiffOn ℝ ∞ (fun y => k y i j) cosmoPoincareBall) →
      cosmoIsDeckInvariant Γ h → cosmoIsDeckInvariant Γ k →
      (∀ y ∈ cosmoPoincareBall, (h y).PosDef ∧ (k y).transpose = k y ∧
        ∑ i, ∑ j, (h y)⁻¹ i j * k y i j = -τ₀) →
      cosmoHamiltonianConstraintOn cosmoPoincareBall h k (fun _ => 0) (fun _ => 0) (fun _ => 0) →
      cosmoMomentumConstraintOn cosmoPoincareBall h k (fun _ => 0) (fun _ => 0) →
      (∀ i j, ∀ m ≤ kₛ, ∀ y ∈ F,
        ‖iteratedFDeriv ℝ m (fun z => h z i j - τ₀⁻¹ ^ 2 * cosmoHypMetric z i j) y‖ < ε ∧
        ‖iteratedFDeriv ℝ m (fun z => k z i j + (3 * τ₀)⁻¹ * cosmoHypMetric z i j) y‖ < ε) →
      ∃ (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (δ : ℝ), 0 < δ ∧
        (∀ a b, ContDiffOn ℝ ∞ (fun X => g X a b)
          {X | τ₀ - δ < X 0 ∧ X 0 < 0 ∧ (Fin.tail X : Fin 3 → ℝ) ∈ cosmoPoincareBall}) ∧
        (∀ X a b, g X a b = g X b a) ∧
        (∀ γ ∈ Γ, ∀ τ : ℝ, ∀ y ∈ cosmoPoincareBall,
          g (cosmoPoint τ (γ y)) 0 0 = g (cosmoPoint τ y) 0 0 ∧
          (cosmoJacobian γ y)ᵀ * cosmoSpatial g (cosmoPoint τ (γ y)) * cosmoJacobian γ y =
            cosmoSpatial g (cosmoPoint τ y)) ∧
        (∀ τ ∈ Ico τ₀ 0, ∀ y ∈ cosmoPoincareBall,
          g (cosmoPoint τ y) 0 0 < 0 ∧ (∀ i : Fin 3, g (cosmoPoint τ y) 0 i.succ = 0) ∧
          (cosmoSpatial g (cosmoPoint τ y)).PosDef ∧
          (∀ a b, cosmoCoordRicci g (cosmoPoint τ y) a b = 0) ∧
          cosmoMeanCurv g (cosmoPoint τ y) = -τ) ∧
        (∀ y ∈ cosmoPoincareBall, ∀ i j : Fin 3,
          g (cosmoPoint τ₀ y) i.succ j.succ = h y i j ∧
            cosmoSecondFF g (cosmoPoint τ₀ y) i j = k y i j) ∧
        (∀ X W, X 0 ∈ Ico τ₀ 0 → (Fin.tail X : Fin 3 → ℝ) ∈ cosmoPoincareBall →
          cosmoIsFutureCausal g X W →
          ∃ γ v : ℝ → Fin 4 → ℝ, γ 0 = X ∧ v 0 = W ∧ cosmoIsCoordGeodesicOn g γ v (Ici 0) ∧
            ∀ s, 0 ≤ s → γ s 0 ∈ Ico τ₀ 0 ∧ (Fin.tail (γ s) : Fin 3 → ℝ) ∈ cosmoPoincareBall) ∧
        (∃ γinf : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
          (∀ i j, ContDiffOn ℝ ∞ (fun y => γinf y i j) cosmoPoincareBall) ∧
          cosmoIsDeckInvariant Γ γinf ∧ (∀ y ∈ cosmoPoincareBall, (γinf y).PosDef) ∧
          (∀ y ∈ cosmoPoincareBall, ∀ i j,
            cosmoCoordRicci γinf y i j = -(2 / 9) * γinf y i j) ∧
          ∀ i j : Fin 3, TendstoUniformlyOn
            (fun τ y => τ ^ 2 * g (cosmoPoint τ y) i.succ j.succ) (fun y => γinf y i j)
            (𝓝[<] 0) F) ∧
        TendstoUniformlyOn
          (fun τ y =>
            let P := cosmoPoint τ y
            let hP := cosmoSpatial g P
            let kP := cosmoSecondFF g P
            let Sh := kP - (cosmoMeanCurv g P / 3) • hP
            τ⁻¹ ^ 2 * ∑ i, ∑ j, ∑ l, ∑ m, hP⁻¹ i l * hP⁻¹ j m * Sh i j * Sh l m)
          (fun _ => 0) (𝓝[<] 0) F

end WantedExt.Physics.Cosmology
