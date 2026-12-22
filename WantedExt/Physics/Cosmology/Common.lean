/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.KerrMetricWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Shared concrete definitions for the cosmology statements

Coordinate tensor calculus on `ℝⁿ` (points `x : Fin n → ℝ`, metrics
`g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`), reusing the coordinate Christoffel symbols and
Riemann tensor `coordChristoffel`, `coordRiemann` of `WantedExt.Physics.KerrMetricWanted`:
Ricci and scalar curvature, the wave operator, geodesics, the `D + 1` split along `x 0`,
the Einstein-scalar constraint equations, periodic fields on the torus, `Cᵏ` closeness, the
FLRW and Kasner metrics, left-invariant geometry of three-dimensional Lie algebras (Bianchi
models) and the expansion and shear of a homogeneous spatial metric `h(t)`.
-/

open Matrix

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- The bilinear form of a matrix: `cosmoMatForm G v w = ∑ i j, v i * G i j * w j`. -/
def cosmoMatForm {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * G i j * w j

/-- The Jacobian matrix `J a i = ∂ᵢ fᵃ (y)` of `f : ℝⁿ → ℝⁿ` at `y`. -/
def cosmoJacobian {n : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a i => fderiv ℝ f y (Pi.single i 1) a

/-- The coordinate partial derivative `∂ᵢ f x = Df(x) eᵢ` of `f : ℝⁿ → ℝ`. -/
def cosmoPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The Ricci tensor `R_{jl} = Rⁱ_{jil}` of a coordinate metric, the trace of the Riemann tensor
`Rⁱ_{jkl} = ∂ₖ Γⁱ_{lj} - ∂ₗ Γⁱ_{kj} + Γⁱ_{km} Γᵐ_{lj} - Γⁱ_{lm} Γᵐ_{kj}` (`coordRiemann`). -/
def cosmoCoordRicci {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j l : Fin n) : ℝ :=
  ∑ i, coordRiemann g x i j i l

/-- The scalar curvature `R = g^{jl} R_{jl}` of a coordinate metric, `g^{jl} = (g x)⁻¹ j l`. -/
def cosmoCoordScalar {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ℝ :=
  ∑ j, ∑ l, (g x)⁻¹ j l * cosmoCoordRicci g x j l

/-- The Einstein tensor `G_{jl} = R_{jl} - ½ R g_{jl}` of a coordinate metric. -/
def cosmoCoordEinstein {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j l : Fin n) : ℝ :=
  cosmoCoordRicci g x j l - (1 / 2) * cosmoCoordScalar g x * g x j l

/-- The wave operator `□_g φ = |det g|^{-1/2} ∂ₐ (|det g|^{1/2} g^{ab} ∂_b φ)`. -/
def cosmoCoordWave {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ a, ∑ b, (1 / Real.sqrt |(g x).det|) *
    cosmoPartial (fun y => Real.sqrt |(g y).det| * (g y)⁻¹ a b * cosmoPartial φ y b) x a

/-- `γ` is an affinely parametrized geodesic of `g` on `S` with velocity `v`: for `s ∈ S`,
`γ' = v` and `v'ⁱ = -Γⁱ_{jk}(γ) vʲ vᵏ`, derivatives taken within `S`. -/
def cosmoIsCoordGeodesicOn {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (γ v : ℝ → Fin n → ℝ) (S : Set ℝ) : Prop :=
  ∀ s ∈ S, HasDerivWithinAt γ (v s) S s ∧
    HasDerivWithinAt v
      (fun i => -∑ j, ∑ k, coordChristoffel g (γ s) i j k * v s j * v s k) S s

/-- `V` is a future-directed causal vector at `X`: `V ≠ 0`, `g(V, V) ≤ 0` and `V⁰ > 0`, the
coordinate `x 0` increasing to the future. -/
def cosmoIsFutureCausal {n : ℕ} (g : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (X V : Fin (n + 1) → ℝ) : Prop :=
  V ≠ 0 ∧ cosmoMatForm (g X) V V ≤ 0 ∧ 0 < V 0

/-- `f` is `ℤᴰ`-periodic, i.e. a field on the torus `Tᴰ = ℝᴰ/ℤᴰ`: `f (x + eᵢ) = f x`. -/
def cosmoTorusPeriodic {D : ℕ} {β : Type*} (f : (Fin D → ℝ) → β) : Prop :=
  ∀ (x : Fin D → ℝ) (i : Fin D), f (x + Pi.single i 1) = f x

/-- `Cᵏ` closeness: `‖Dʲ (f - f₀) x‖ < ε` for every `j ≤ k` and every `x`. -/
def cosmoCkClose {D : ℕ} (k : ℕ) (ε : ℝ) (f f₀ : (Fin D → ℝ) → ℝ) : Prop :=
  ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j (fun y => f y - f₀ y) x‖ < ε

/-- The point `(t, x) ∈ ℝ^{D+1}` with time coordinate `t` and spatial coordinates `x`. -/
def cosmoPoint {D : ℕ} (t : ℝ) (x : Fin D → ℝ) : Fin (D + 1) → ℝ :=
  Fin.cons t x

/-- The spatial metric `h_{ij} = g_{ij}`, `i, j ≥ 1`, of a coordinate metric on `ℝ^{D+1}`. -/
def cosmoSpatial {D : ℕ} (g : (Fin (D + 1) → ℝ) → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (X : Fin (D + 1) → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j => g X i.succ j.succ

/-- The lapse `N = (-1 / g^{00})^{1/2}` of the slicing by `x 0 = const`. -/
def cosmoLapse {D : ℕ} (g : (Fin (D + 1) → ℝ) → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (X : Fin (D + 1) → ℝ) : ℝ :=
  Real.sqrt (-1 / (g X)⁻¹ 0 0)

/-- The squared norm `|β|²_h = h^{ij} β_i β_j` of the shift `β_i = g_{0i}`. -/
def cosmoShiftSq {D : ℕ} (g : (Fin (D + 1) → ℝ) → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (X : Fin (D + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, (cosmoSpatial g X)⁻¹ i j * g X 0 i.succ * g X 0 j.succ

/-- The second fundamental form `k_{ij} = (2N)⁻¹ ∂₀ g_{ij}` of `x 0 = const` for a metric with
zero shift (`g_{0i} = 0`), sign convention `k = ∇n` for the future unit normal `n = N⁻¹ ∂₀`, so
that `tr k > 0` for expansion. -/
def cosmoSecondFF {D : ℕ} (g : (Fin (D + 1) → ℝ) → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (X : Fin (D + 1) → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j => (1 / (2 * cosmoLapse g X)) * cosmoPartial (fun Y => g Y i.succ j.succ) X 0

/-- The mean curvature `tr_h k = h^{ij} k_{ij}` of `x 0 = const`, zero shift. -/
def cosmoMeanCurv {D : ℕ} (g : (Fin (D + 1) → ℝ) → Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ)
    (X : Fin (D + 1) → ℝ) : ℝ :=
  ∑ i, ∑ j, (cosmoSpatial g X)⁻¹ i j * cosmoSecondFF g X i j

/-- The Hamiltonian constraint of the Einstein-scalar field system with potential `V` (units
`8πG = 1`) for data `(h, k, φ₀, φ₁)` on an open set `U ⊆ ℝᴰ`:
`R(h) + (h^{ij}k_{ij})² - h^{il}h^{jm}k_{ij}k_{lm} = φ₁² + h^{ij}∂ᵢφ₀∂ⱼφ₀ + 2V(φ₀)`. -/
def cosmoHamiltonianConstraintOn {D : ℕ} (U : Set (Fin D → ℝ))
    (h k : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (φ₀ φ₁ : (Fin D → ℝ) → ℝ) (V : ℝ → ℝ) : Prop :=
  ∀ x ∈ U, cosmoCoordScalar h x + (∑ i, ∑ j, (h x)⁻¹ i j * k x i j) ^ 2 -
      ∑ i, ∑ j, ∑ l, ∑ m, (h x)⁻¹ i l * (h x)⁻¹ j m * k x i j * k x l m =
    φ₁ x ^ 2 + ∑ i, ∑ j, (h x)⁻¹ i j * cosmoPartial φ₀ x i * cosmoPartial φ₀ x j +
      2 * V (φ₀ x)

/-- The Hamiltonian constraint on all of `ℝᴰ` (`cosmoHamiltonianConstraintOn Set.univ`). -/
def cosmoHamiltonianConstraint {D : ℕ} (h k : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (φ₀ φ₁ : (Fin D → ℝ) → ℝ) (V : ℝ → ℝ) : Prop :=
  cosmoHamiltonianConstraintOn Set.univ h k φ₀ φ₁ V

/-- The momentum constraint of the Einstein-scalar field system for data `(h, k, φ₀, φ₁)` on `U`
(sign convention `k = ∇n`): `h^{jl} D_l k_{ji} - ∂ᵢ (h^{jl}k_{jl}) = φ₁ ∂ᵢ φ₀`, with
`D_l k_{ji} = ∂_l k_{ji} - Γᵐ_{lj} k_{mi} - Γᵐ_{li} k_{jm}`, `Γ = coordChristoffel h`. -/
def cosmoMomentumConstraintOn {D : ℕ} (U : Set (Fin D → ℝ))
    (h k : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ) (φ₀ φ₁ : (Fin D → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, ∀ i, (∑ j, ∑ l, (h x)⁻¹ j l *
      (cosmoPartial (fun y => k y j i) x l -
        ∑ m, (coordChristoffel h x m l j * k x m i + coordChristoffel h x m l i * k x j m))) -
      cosmoPartial (fun y => ∑ j, ∑ l, (h y)⁻¹ j l * k y j l) x i =
    φ₁ x * cosmoPartial φ₀ x i

/-- The momentum constraint on all of `ℝᴰ` (`cosmoMomentumConstraintOn Set.univ`). -/
def cosmoMomentumConstraint {D : ℕ} (h k : (Fin D → ℝ) → Matrix (Fin D) (Fin D) ℝ)
    (φ₀ φ₁ : (Fin D → ℝ) → ℝ) : Prop :=
  cosmoMomentumConstraintOn Set.univ h k φ₀ φ₁

/-- The FLRW metric `-dt² + a(t)² (1 + K|x|²/4)⁻² δᵢⱼ dxⁱdxʲ` in isotropic coordinates
`X = (t, x)`; the spatial factor has constant sectional curvature `K`. -/
def cosmoFLRWMetric (a : ℝ → ℝ) (K : ℝ) (X : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (Fin.cons (-1) fun _ : Fin 3 =>
    a (X 0) ^ 2 / (1 + K / 4 * ∑ i : Fin 3, X i.succ ^ 2) ^ 2)

/-- The generalized Kasner metric `-dt² + ∑ᵢ t^{2qᵢ} (dxⁱ)²` on `ℝ^{D+1}`, `t = X 0 > 0`. -/
def cosmoKasnerMetric {D : ℕ} (q : Fin D → ℝ) (X : Fin (D + 1) → ℝ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  Matrix.diagonal (Fin.cons (-1) fun i : Fin D => X 0 ^ (2 * q i))

/-- Structure constants `C i j k` (`[eᵢ, eⱼ] = ∑ₖ C i j k eₖ`) of a three-dimensional real Lie
algebra: antisymmetry `C i j k = -C j i k` and the Jacobi identity
`∑ₗ (C i j l C l k m + C j k l C l i m + C k i l C l j m) = 0`. -/
def cosmoIsLieStructure (C : Fin 3 → Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j k, C i j k = -C j i k) ∧
    ∀ i j k m, ∑ l, (C i j l * C l k m + C j k l * C l i m + C k i l * C l j m) = 0

/-- The Killing form `B(eᵢ, eⱼ) = tr (ad eᵢ ∘ ad eⱼ) = ∑ₖₗ C j k l * C i l k`. -/
def cosmoLieKilling (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ k, ∑ l, C j k l * C i l k

/-- The scalar curvature of the left-invariant metric `h` (Gram matrix `h i j = ⟨eᵢ, eⱼ⟩`) on a
Lie group with structure constants `C` (Besse, *Einstein Manifolds*, Cor. 7.39):
`s = -¼ ∑ |[Xₐ, X_b]|² - ½ ∑ B(Xₐ, Xₐ) - |Z|²` over an orthonormal basis `Xₐ`, where
`⟨Z, X⟩ = tr ad X`; in the basis `eᵢ`, with `hⁱʲ = (h⁻¹) i j` and `zᵢ = ∑ₖ C i k k`,
`s = -¼ hⁱᵏ hʲˡ h_{mp} Cᵢⱼᵐ C_{kl}ᵖ - ½ hⁱʲ B(eᵢ, eⱼ) - hⁱʲ zᵢ zⱼ`. -/
def cosmoLieScalarCurv (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(1 / 4) * ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ p,
      h⁻¹ i k * h⁻¹ j l * h m p * C i j m * C k l p -
    (1 / 2) * ∑ i, ∑ j, h⁻¹ i j * cosmoLieKilling C i j -
    ∑ i, ∑ j, h⁻¹ i j * (∑ k, C i k k) * (∑ k, C j k k)

/-- The entrywise time derivative `ḣ(t)ᵢⱼ = d/dt hᵢⱼ(t)` of a matrix-valued function. -/
def cosmoMatDeriv {n : ℕ} (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => deriv (fun s => h s i j) t

/-- The mean curvature `K = ½ tr (h⁻¹ ḣ)` of the homogeneous slices of
`-dt² + hᵢⱼ(t) σⁱ σʲ` (second fundamental form `kᵢⱼ = ½ ḣᵢⱼ`). -/
def cosmoBianchiExpansion (h : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * Matrix.trace ((h t)⁻¹ * cosmoMatDeriv h t)

/-- The shear scalar `σ_{ab}σ^{ab} = k_{ij}k^{ij} - K²/3 = ¼ tr ((h⁻¹ḣ)²) - K²/3`. -/
def cosmoBianchiShearSq (h : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) : ℝ :=
  (1 / 4) * Matrix.trace ((h t)⁻¹ * cosmoMatDeriv h t * ((h t)⁻¹ * cosmoMatDeriv h t)) -
    cosmoBianchiExpansion h t ^ 2 / 3

end WantedExt.Physics.Cosmology
