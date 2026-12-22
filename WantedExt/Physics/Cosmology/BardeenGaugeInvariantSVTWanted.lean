/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.Cosmology.Common
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Bardeen's gauge-invariant scalar–vector–tensor decomposition -/

open Set Matrix MeasureTheory
open scoped ContDiff

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- A function on `I × ℝ³` (points `X = (η, x)`) is smooth on `{X 0 ∈ I}`, uniformly rapidly
decreasing in `x` together with all space-time derivatives on compact time slices `K ⊆ I`, and
has all spatial moments vanishing (Lizorkin class, closed under `∂_η`, `∂_i` and `Δ⁻¹`). -/
def cosmoSmoothSchwartz (I : Set ℝ) (f : (Fin 4 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f {X | X 0 ∈ I} ∧
  (∀ K ⊆ I, IsCompact K → ∀ k m : ℕ, ∃ C : ℝ, ∀ X : Fin 4 → ℝ, X 0 ∈ K →
    ‖(Fin.tail X : Fin 3 → ℝ)‖ ^ k * ‖iteratedFDeriv ℝ m f X‖ ≤ C) ∧
  ∀ η ∈ I, ∀ α : Fin 3 → ℕ, ∫ x : Fin 3 → ℝ, (∏ i, x i ^ α i) * f (cosmoPoint η x) = 0

/-- Scalar–vector–tensor variables of a metric perturbation of spatially flat FLRW: scalars
`A, B, ψ, E`, vectors `S, F` and a tensor `h` on `I × ℝ³`. -/
structure cosmoSVTPerturbation where
  /-- The lapse perturbation `A`. -/
  A : (Fin 4 → ℝ) → ℝ
  /-- The scalar shift `B`. -/
  B : (Fin 4 → ℝ) → ℝ
  /-- The curvature perturbation `ψ`. -/
  ψ : (Fin 4 → ℝ) → ℝ
  /-- The scalar anisotropic potential `E`. -/
  E : (Fin 4 → ℝ) → ℝ
  /-- The transverse vector shift `S`. -/
  S : (Fin 4 → ℝ) → Fin 3 → ℝ
  /-- The transverse vector potential `F`. -/
  F : (Fin 4 → ℝ) → Fin 3 → ℝ
  /-- The transverse-traceless tensor `h`. -/
  h : (Fin 4 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ

/-- Admissible SVT variables: all components smooth and Schwartz in `x` (`cosmoSmoothSchwartz`),
`∂ⁱSᵢ = ∂ⁱFᵢ = 0`, `h` symmetric with `∂ⁱhᵢⱼ = 0` and `hⁱᵢ = 0`. -/
def cosmoSVTAdmissible (I : Set ℝ) (p : cosmoSVTPerturbation) : Prop :=
  cosmoSmoothSchwartz I p.A ∧ cosmoSmoothSchwartz I p.B ∧ cosmoSmoothSchwartz I p.ψ ∧
  cosmoSmoothSchwartz I p.E ∧ (∀ i, cosmoSmoothSchwartz I (fun X => p.S X i)) ∧
  (∀ i, cosmoSmoothSchwartz I (fun X => p.F X i)) ∧
  (∀ i j, cosmoSmoothSchwartz I (fun X => p.h X i j)) ∧
  ∀ X, X 0 ∈ I → (∑ i, cosmoPartial (fun Y => p.S Y i) X i.succ) = 0 ∧
    (∑ i, cosmoPartial (fun Y => p.F Y i) X i.succ) = 0 ∧
    (∀ i j, p.h X i j = p.h X j i) ∧ (∑ i, p.h X i i) = 0 ∧
    ∀ j, (∑ i, cosmoPartial (fun Y => p.h Y i j) X i.succ) = 0

/-- The metric perturbation of the SVT variables, `a²` times
`-2A dη² + 2(∂ᵢB + Sᵢ) dη dxⁱ + (-2ψδᵢⱼ + 2∂ᵢ∂ⱼE + ∂ᵢFⱼ + ∂ⱼFᵢ + hᵢⱼ) dxⁱdxʲ`. -/
def cosmoSVTMetric (a : ℝ → ℝ) (p : cosmoSVTPerturbation) (X : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let d := fun (f : (Fin 4 → ℝ) → ℝ) (i : Fin 3) => cosmoPartial f X i.succ
  let shift := fun i : Fin 3 => d p.B i + p.S X i
  let space := fun i j : Fin 3 => -2 * p.ψ X * (if i = j then 1 else 0) +
    2 * cosmoPartial (fun Y => cosmoPartial p.E Y j.succ) X i.succ +
    d (fun Y => p.F Y j) i + d (fun Y => p.F Y i) j + p.h X i j
  a (X 0) ^ 2 • Matrix.of (Fin.cons (Fin.cons (-2 * p.A X) shift : Fin 4 → ℝ)
    (fun i : Fin 3 => (Fin.cons (shift i) (space i) : Fin 4 → ℝ)) : Fin 4 → Fin 4 → ℝ)

/-- The spatially flat FLRW metric in conformal time, `a(η)² (-dη² + |dx|²)`. -/
def cosmoConformalFLRW (a : ℝ → ℝ) (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  a (X 0) ^ 2 • Matrix.diagonal (Fin.cons (-1) (fun _ : Fin 3 => 1) : Fin 4 → ℝ)

/-- The Lie derivative of a coordinate metric along `ξ`:
`(𝓛_ξ ḡ)_{μν} = ξ^λ ∂_λ ḡ_{μν} + ḡ_{λν} ∂_μ ξ^λ + ḡ_{μλ} ∂_ν ξ^λ`. -/
def cosmoLieDerivMetric (gb : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ∑ l, (ξ X l * cosmoPartial (fun Y => gb Y μ ν) X l +
    gb X l ν * cosmoPartial (fun Y => ξ Y l) X μ + gb X μ l * cosmoPartial (fun Y => ξ Y l) X ν)

/-- The linearized mixed Einstein tensor
`δGᵘ_ν = d/dε|₀ ((ḡ + ε δg)⁻¹ G(ḡ + ε δg))ᵘ_ν`. -/
def cosmoLinEinsteinMixed (gb dg : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (X : Fin 4 → ℝ)
    (μ ν : Fin 4) : ℝ :=
  deriv (fun ε : ℝ => ∑ κ, (gb X + ε • dg X)⁻¹ μ κ *
    cosmoCoordEinstein (fun Y => gb Y + ε • dg Y) X κ ν) 0

end WantedExt.Physics.Cosmology

end

end

namespace WantedExt.Physics.Cosmology

/-- **Lifshitz–Bardeen theorem.** Background `ḡ = a(η)²(-dη² + |dx|²)` on `I × ℝ³`, `a > 0`
smooth, `𝓗 = a'/a`, `' = ∂_η`, units `c = 8πG = 1`; perturbations are smooth and Schwartz in `x`.

(i) Every symmetric perturbation `δg` of this class equals `cosmoSVTMetric a p` for exactly
one admissible `p = (A, B, ψ, E, S, F, h)`.
(ii) Under `δg ↦ δg - 𝓛_ξ ḡ` with `ξ = T∂_η + (∂ⁱL + Lⁱ)∂ᵢ`, `∂ᵢLⁱ = 0`: `A ↦ A - T' - 𝓗T`,
`B ↦ B + T - L'`, `ψ ↦ ψ + 𝓗T`, `E ↦ E - L`, `Sᵢ ↦ Sᵢ - Lᵢ'`, `Fᵢ ↦ Fᵢ - Lᵢ`, `hᵢⱼ ↦ hᵢⱼ`.
(iii) `Φ = A + 𝓗(B - E') + (B - E')'`, `Ψ = ψ - 𝓗(B - E')`, `Vᵢ = Sᵢ - Fᵢ'` and `hᵢⱼ` are gauge
invariant; the gauge `T = E' - B`, `L = E`, `Lⁱ = Fⁱ` reaches the longitudinal gauge
`B = E = 0`, `F = 0`, where `A = Φ`, `ψ = Ψ`, `S = V`; and two perturbations with the same
invariants differ by a gauge transformation, so perturbations modulo gauge correspond
bijectively to `(Φ, Ψ, Vᵢ, hᵢⱼ)`.
(iv) The linearized Einstein equations decouple. In longitudinal scalar form
(`B = E = S = F = h = 0`) the off-diagonal spatial components of `δGⁱⱼ` (anisotropic stress)
all vanish only if `Φ = Ψ`; for a pure tensor perturbation
`δGⁱⱼ = (2a²)⁻¹ (hᵢⱼ'' + 2𝓗hᵢⱼ' - ∇²hᵢⱼ)`, so without tensor anisotropic stress
`h'' + 2𝓗h' - ∇²h = 0`.

Sources: E. M. Lifshitz, "On the gravitational stability of the expanding universe", J. Phys.
(USSR) 10 (1946), 116; J. M. Bardeen, "Gauge-invariant cosmological perturbations", Phys. Rev.
D 22 (1980), 1882–1905, https://doi.org/10.1103/PhysRevD.22.1882; V. F. Mukhanov,
H. A. Feldman and R. H. Brandenberger, Phys. Rep. 215 (1992), 203–333,
https://doi.org/10.1016/0370-1573(92)90044-Z; V. Mukhanov, *Physical Foundations of
Cosmology*, Cambridge University Press, 2005, ISBN 978-0-521-56398-7, Chapter 7. -/
public theorem_wanted bardeen_gauge_invariant_svt (I : Set ℝ) (hI : IsOpen I)
    (hIc : IsPreconnected I) (a : ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a I) (hapos : ∀ η ∈ I, 0 < a η) :
    let 𝓗 := fun η => deriv a η / a η
    let gb := cosmoConformalFLRW a
    let dη := fun (f : (Fin 4 → ℝ) → ℝ) (X : Fin 4 → ℝ) => cosmoPartial f X 0
    let gauge := fun (p : cosmoSVTPerturbation) (T L : (Fin 4 → ℝ) → ℝ)
        (Lv : (Fin 4 → ℝ) → Fin 3 → ℝ) =>
      ({ A := fun X => p.A X - dη T X - 𝓗 (X 0) * T X
         B := fun X => p.B X + T X - dη L X
         ψ := fun X => p.ψ X + 𝓗 (X 0) * T X
         E := fun X => p.E X - L X
         S := fun X i => p.S X i - dη (fun Y => Lv Y i) X
         F := fun X i => p.F X i - Lv X i
         h := p.h } : cosmoSVTPerturbation)
    let ξ := fun (T L : (Fin 4 → ℝ) → ℝ) (Lv : (Fin 4 → ℝ) → Fin 3 → ℝ) (X : Fin 4 → ℝ) =>
      (Fin.cons (T X) (fun i : Fin 3 => cosmoPartial L X i.succ + Lv X i) : Fin 4 → ℝ)
    let GaugeOK := fun (T L : (Fin 4 → ℝ) → ℝ) (Lv : (Fin 4 → ℝ) → Fin 3 → ℝ) =>
      cosmoSmoothSchwartz I T ∧ cosmoSmoothSchwartz I L ∧
        (∀ i, cosmoSmoothSchwartz I (fun X => Lv X i)) ∧
        ∀ X, X 0 ∈ I → (∑ i, cosmoPartial (fun Y => Lv Y i) X i.succ) = 0
    let BmE := fun (p : cosmoSVTPerturbation) (X : Fin 4 → ℝ) => p.B X - dη p.E X
    let Φ := fun (p : cosmoSVTPerturbation) (X : Fin 4 → ℝ) =>
      p.A X + 𝓗 (X 0) * BmE p X + dη (BmE p) X
    let Ψ := fun (p : cosmoSVTPerturbation) (X : Fin 4 → ℝ) => p.ψ X - 𝓗 (X 0) * BmE p X
    let V := fun (p : cosmoSVTPerturbation) (X : Fin 4 → ℝ) (i : Fin 3) =>
      p.S X i - dη (fun Y => p.F Y i) X
    -- (i) unique decomposition
    (∀ dg : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ μ ν, cosmoSmoothSchwartz I (fun X => dg X μ ν)) → (∀ X μ ν, dg X μ ν = dg X ν μ) →
      ∃! p : cosmoSVTPerturbation, cosmoSVTAdmissible I p ∧
        ∀ X, X 0 ∈ I → cosmoSVTMetric a p X = dg X) ∧
    -- (ii) gauge transformations
    (∀ p : cosmoSVTPerturbation, cosmoSVTAdmissible I p → ∀ T L Lv, GaugeOK T L Lv →
      cosmoSVTAdmissible I (gauge p T L Lv) ∧ ∀ X, X 0 ∈ I →
        cosmoSVTMetric a p X - cosmoLieDerivMetric gb (ξ T L Lv) X =
          cosmoSVTMetric a (gauge p T L Lv) X) ∧
    -- (iii) gauge invariants, longitudinal gauge, bijectivity
    (∀ p : cosmoSVTPerturbation, cosmoSVTAdmissible I p → ∀ T L Lv, GaugeOK T L Lv →
      ∀ X, X 0 ∈ I → Φ (gauge p T L Lv) X = Φ p X ∧ Ψ (gauge p T L Lv) X = Ψ p X ∧
        V (gauge p T L Lv) X = V p X ∧ (gauge p T L Lv).h X = p.h X) ∧
    (∀ p : cosmoSVTPerturbation, cosmoSVTAdmissible I p →
      let q := gauge p (fun X => -BmE p X) p.E p.F
      GaugeOK (fun X => -BmE p X) p.E p.F ∧
      ∀ X, X 0 ∈ I → q.B X = 0 ∧ q.E X = 0 ∧ q.F X = 0 ∧ q.A X = Φ p X ∧ q.ψ X = Ψ p X ∧
        q.S X = V p X) ∧
    (∀ p₁ p₂ : cosmoSVTPerturbation, cosmoSVTAdmissible I p₁ → cosmoSVTAdmissible I p₂ →
      (∀ X, X 0 ∈ I → Φ p₁ X = Φ p₂ X ∧ Ψ p₁ X = Ψ p₂ X ∧ V p₁ X = V p₂ X ∧
        p₁.h X = p₂.h X) →
      ∃ T L Lv, GaugeOK T L Lv ∧ ∀ X, X 0 ∈ I →
        cosmoSVTMetric a (gauge p₁ T L Lv) X = cosmoSVTMetric a p₂ X) ∧
    -- (iv) decoupling
    (∀ p : cosmoSVTPerturbation, cosmoSVTAdmissible I p →
      (∀ X, p.B X = 0 ∧ p.E X = 0 ∧ p.S X = 0 ∧ p.F X = 0 ∧ p.h X = 0) →
      (∀ X, X 0 ∈ I → ∀ i j : Fin 3, i ≠ j →
        cosmoLinEinsteinMixed gb (cosmoSVTMetric a p) X i.succ j.succ = 0) →
      ∀ X, X 0 ∈ I → p.A X = p.ψ X) ∧
    (∀ p : cosmoSVTPerturbation, cosmoSVTAdmissible I p →
      (∀ X, p.A X = 0 ∧ p.B X = 0 ∧ p.ψ X = 0 ∧ p.E X = 0 ∧ p.S X = 0 ∧ p.F X = 0) →
      ∀ X, X 0 ∈ I → ∀ i j : Fin 3,
        cosmoLinEinsteinMixed gb (cosmoSVTMetric a p) X i.succ j.succ =
          1 / (2 * a (X 0) ^ 2) * (dη (dη (fun Y => p.h Y i j)) X +
            2 * 𝓗 (X 0) * dη (fun Y => p.h Y i j) X -
            ∑ k : Fin 3, cosmoPartial (fun Y => cosmoPartial (fun Z => p.h Z i j) Y k.succ)
              X k.succ))

end WantedExt.Physics.Cosmology
