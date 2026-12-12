/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Physics.KerrMetricWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shared coordinate tools for black hole and relativistic matter statements

Points of `ℝⁿ` are `x : Fin n → ℝ`. A metric in coordinates is a function
`g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`; partial derivatives are
`∂ₖ f x = fderiv ℝ f x (Pi.single k 1)`. The Christoffel symbols and the Riemann tensor are
`coordChristoffel` and `coordRiemann` from `WantedExt.Physics.KerrMetricWanted`; the Kerr metric
`kerrMetric` and its ingoing form `kerrMetricIngoing` come from the same module.
Signature `(-, +, …, +)`, units `G = c = 1`.
-/

@[expose] public section

open Set Filter Topology Asymptotics Matrix Real MeasureTheory
open scoped ContDiff ENNReal

noncomputable section

namespace WantedExt.Physics.BlackHoles

/-- The coordinate partial derivative `∂ₖ f (x) = Df(x)(eₖ)` of `f : ℝⁿ → ℝ`, where
`eₖ = Pi.single k 1` is the `k`-th standard basis vector. -/
def bhCoordPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  fderiv ℝ f x (Pi.single k 1)

/-- The coordinate differential `(df)ₖ = ∂ₖ f (x)` of `f : ℝⁿ → ℝ` at `x`, as a covector. -/
def bhGrad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun k => bhCoordPartial f x k

/-- The Jacobian matrix `(DΦ)ᵢⱼ = ∂ⱼ Φⁱ (x)` of a map `Φ : ℝⁿ → ℝᵐ` at `x`. -/
def bhJacobian {m n : ℕ} (Φ : (Fin n → ℝ) → Fin m → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => bhCoordPartial (fun y => Φ y i) x j

/-- The bilinear form `A(v, w) = ∑ᵢ ∑ⱼ Aᵢⱼ vⁱ wʲ` of a square matrix `A`. With `A = g x` it is
the metric pairing `g(v, w)` of vectors; with `A = (g x)⁻¹` the pairing `g⁻¹(α, β)` of
covectors. -/
def bhMetricPair {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * v i * w j

/-- The Ricci tensor `Rⱼₗ = Rⁱⱼᵢₗ` of a coordinate metric `g`, the contraction of
`coordRiemann g x i j k l = Rⁱⱼₖₗ = ∂ₖ Γⁱₗⱼ - ∂ₗ Γⁱₖⱼ + Γⁱₖₘ Γᵐₗⱼ - Γⁱₗₘ Γᵐₖⱼ` over its first and
third indices. -/
def bhCoordRicci {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j l : Fin n) : ℝ :=
  ∑ i, coordRiemann g x i j i l

/-- The scalar curvature `R = gʲˡ Rⱼₗ` of a coordinate metric `g`. -/
def bhCoordScalarCurvature {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ j, ∑ l, (g x)⁻¹ j l * bhCoordRicci g x j l

/-- The Einstein tensor `Gⱼₗ = Rⱼₗ - (R / 2) gⱼₗ` of a coordinate metric `g`, as a matrix. -/
def bhCoordEinstein {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j l => bhCoordRicci g x j l - bhCoordScalarCurvature g x / 2 * g x j l

/-- The covariant Hessian `∇ᵢ∇ⱼ f = ∂ᵢ∂ⱼ f - Γᵏᵢⱼ ∂ₖ f` of a function `f` for a coordinate
metric `g`. -/
def bhCoordHessian {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  bhCoordPartial (fun y => bhCoordPartial f y j) x i -
    ∑ k, coordChristoffel g x k i j * bhCoordPartial f x k

/-- The Laplace–Beltrami operator `gⁱʲ ∇ᵢ∇ⱼ f`: the wave operator `□_g f` for a Lorentzian `g`,
the Laplacian `Δ_g f` for a Riemannian `g`. -/
def bhWaveOp {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (g x)⁻¹ i j * bhCoordHessian g f x i j

/-- The Lie derivative of a covariant 2-tensor field `T` along a vector field `X`:
`(𝓛_X T)ᵢⱼ = Xᵏ ∂ₖ Tᵢⱼ + Tₖⱼ ∂ᵢ Xᵏ + Tᵢₖ ∂ⱼ Xᵏ`. -/
def bhLieDerivTensor {n : ℕ} (T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k, (X x k * bhCoordPartial (fun y => T y i j) x k +
    T x k j * bhCoordPartial (fun y => X y k) x i +
    T x i k * bhCoordPartial (fun y => X y k) x j)

/-- `X` is a Killing field of `g` on `U`: `(𝓛_X g)ᵢⱼ = 0` at every point of `U`. -/
def bhIsKillingFieldOn {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin n → ℝ) → Fin n → ℝ) (U : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ i j, bhLieDerivTensor g X x i j = 0

/-- The Lie bracket `[X, Y]ⁱ = Xᵏ ∂ₖ Yⁱ - Yᵏ ∂ₖ Xⁱ` of two vector fields. -/
def bhLieBracket {n : ℕ} (X Y : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ k, (X x k * bhCoordPartial (fun y => Y y i) x k -
    Y x k * bhCoordPartial (fun y => X y i) x k)

/-- The covariant derivative `∇ₖ Xⁱ = ∂ₖ Xⁱ + Γⁱₖₗ Xˡ` of a vector field `X`. -/
def bhCovDerivVector {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (k i : Fin n) : ℝ :=
  bhCoordPartial (fun y => X y i) x k + ∑ l, coordChristoffel g x i k l * X x l

/-- The self-acceleration `(∇_X X)ⁱ = Xᵏ ∇ₖ Xⁱ` of a vector field `X`. -/
def bhVectorAccel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (X : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => ∑ k, X x k * bhCovDerivVector g X x k i

/-- A symmetric matrix `A` of size `n + 1` is Lorentzian, of signature `(-, +, …, +)`: some
invertible `P` has `Pᵀ A P = diag(-1, 1, …, 1)`. -/
def bhIsLorentzianMatrix {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsUnit P ∧
    Pᵀ * A * P = diagonal (fun i => if i = 0 then (-1 : ℝ) else 1)

/-- `g` is a smooth Lorentzian metric on the open set `U ⊆ ℝⁿ⁺¹`: `U` is open, every component
`gᵢⱼ` is `C^∞` on `U`, and `g x` is Lorentzian at every `x ∈ U`. -/
def bhIsSmoothLorentzianOn {n : ℕ} (g : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (U : Set (Fin (n + 1) → ℝ)) : Prop :=
  IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) U) ∧ ∀ x ∈ U, bhIsLorentzianMatrix (g x)

/-- `γ` is a smooth Riemannian metric on the open set `U ⊆ ℝⁿ`: `U` is open, every component is
`C^∞` on `U`, and `γ x` is symmetric positive definite at every `x ∈ U`. -/
def bhIsSmoothRiemannianOn {n : ℕ} (γ : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (Fin n → ℝ)) : Prop :=
  IsOpen U ∧ (∀ i j, ContDiffOn ℝ ∞ (fun x => γ x i j) U) ∧ ∀ x ∈ U, (γ x).PosDef

/-- The dominant energy condition for a symmetric tensor `T` at a point with metric `A`:
`T(Y, Z) ≥ 0` whenever `Y`, `Z` are timelike, `A(Y, Y) < 0`, `A(Z, Z) < 0`, and lie in the same
time cone, `A(Y, Z) < 0`. By continuity this is equivalent to `T(Y, Z) ≥ 0` for all
future-directed causal `Y`, `Z`, i.e. to `-Tᵘᵥ Yᵛ` being future causal or zero for every future
causal `Y`. -/
def bhDominantEnergy {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ Y Z : Fin n → ℝ, bhMetricPair A Y Y < 0 → bhMetricPair A Z Z < 0 → bhMetricPair A Y Z < 0 →
    0 ≤ bhMetricPair T Y Z

/-- The zero set `{Φ = 0} ∩ U` is a null hypersurface: `Φ` is `C^∞` on `U` and at each of its
zeros `dΦ ≠ 0` and `g⁻¹(dΦ, dΦ) = 0`. -/
def bhIsNullHypersurface {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (Fin n → ℝ)) (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ ∞ Φ U ∧ ∀ x ∈ U, Φ x = 0 →
    bhGrad Φ x ≠ 0 ∧ bhMetricPair (g x)⁻¹ (bhGrad Φ x) (bhGrad Φ x) = 0

/-- `{Φ = 0} ∩ U` is a Killing horizon of `K`: `K` is a Killing field on `U`, the zero set is a
null hypersurface, and on it `K ≠ 0` is tangent (`Kⁱ ∂ᵢΦ = 0`) and null (`g(K, K) = 0`), hence
normal to the hypersurface. -/
def bhIsKillingHorizon {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (Fin n → ℝ)) (K : (Fin n → ℝ) → Fin n → ℝ) (Φ : (Fin n → ℝ) → ℝ) : Prop :=
  bhIsKillingFieldOn g K U ∧ bhIsNullHypersurface g U Φ ∧
    ∀ x ∈ U, Φ x = 0 → K x ≠ 0 ∧ ∑ i, K x i * bhCoordPartial Φ x i = 0 ∧
      bhMetricPair (g x) (K x) (K x) = 0

/-- `κ` is the surface gravity of `K` on `{Φ = 0} ∩ U`: `Kᵛ ∇ᵥ Kᵘ = κ Kᵘ` there. -/
def bhSurfaceGravity {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (U : Set (Fin n → ℝ)) (K : (Fin n → ℝ) → Fin n → ℝ) (Φ : (Fin n → ℝ) → ℝ)
    (κ : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ U, Φ x = 0 → bhVectorAccel g K x = κ x • K x

/-- A `C¹` curve `γ` is future-directed timelike on `s` for the metric `g` and time orientation
`τ`: its velocity `v = γ'` (within `s`) has `g(v, v) < 0` and `g(v, τ) < 0`. -/
def bhIsFutureTimelikeCurveOn {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (τ : (Fin n → ℝ) → Fin n → ℝ) (γ : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 γ s ∧ ∀ t ∈ s,
    bhMetricPair (g (γ t)) (derivWithin γ s t) (derivWithin γ s t) < 0 ∧
      bhMetricPair (g (γ t)) (derivWithin γ s t) (τ (γ t)) < 0

/-- A `C¹` curve `γ` is future-directed causal on `s`: its velocity `v = γ'` (within `s`) has
`v ≠ 0`, `g(v, v) ≤ 0` and `g(v, τ) < 0`. -/
def bhIsFutureCausalCurveOn {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (τ : (Fin n → ℝ) → Fin n → ℝ) (γ : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 γ s ∧ ∀ t ∈ s, derivWithin γ s t ≠ 0 ∧
    bhMetricPair (g (γ t)) (derivWithin γ s t) (derivWithin γ s t) ≤ 0 ∧
      bhMetricPair (g (γ t)) (derivWithin γ s t) (τ (γ t)) < 0

/-- The chronological future `I⁺(A; U)`: points `q` reached from a point of `A` by a
future-directed timelike `C¹` curve `γ : [a, b] → U`, `γ a ∈ A`, `γ b = q`. -/
def bhChronoFuture {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (τ : (Fin n → ℝ) → Fin n → ℝ) (U A : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {q | ∃ (γ : ℝ → Fin n → ℝ) (a b : ℝ), a < b ∧ bhIsFutureTimelikeCurveOn g τ γ (Icc a b) ∧
    (∀ t ∈ Icc a b, γ t ∈ U) ∧ γ a ∈ A ∧ γ b = q}

/-- The chronological past `I⁻(A; U)`: points `q` from which a future-directed timelike `C¹`
curve `γ : [a, b] → U` reaches `A`, `γ a = q`, `γ b ∈ A`. -/
def bhChronoPast {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (τ : (Fin n → ℝ) → Fin n → ℝ) (U A : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {q | ∃ (γ : ℝ → Fin n → ℝ) (a b : ℝ), a < b ∧ bhIsFutureTimelikeCurveOn g τ γ (Icc a b) ∧
    (∀ t ∈ Icc a b, γ t ∈ U) ∧ γ a = q ∧ γ b ∈ A}

/-- The causal past `J⁻(A; U)`: `A ∩ U` together with the points `q` from which a
future-directed causal `C¹` curve `γ : [a, b] → U` reaches `A`, `γ a = q`, `γ b ∈ A`. -/
def bhCausalPast {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (τ : (Fin n → ℝ) → Fin n → ℝ) (U A : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  (A ∩ U) ∪ {q | ∃ (γ : ℝ → Fin n → ℝ) (a b : ℝ), a < b ∧
    bhIsFutureCausalCurveOn g τ γ (Icc a b) ∧ (∀ t ∈ Icc a b, γ t ∈ U) ∧ γ a = q ∧ γ b ∈ A}

/-- `S` is a Cauchy surface of `D`: `S ⊆ D`, and every future-directed timelike `C¹` curve
`γ : ℝ → D` that is inextendible in `D` (no limit point in `D` as `t → ±∞`) meets `S` at exactly
one parameter. -/
def bhIsCauchySurfaceIn {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (τ : (Fin n → ℝ) → Fin n → ℝ) (D S : Set (Fin n → ℝ)) : Prop :=
  S ⊆ D ∧ ∀ γ : ℝ → Fin n → ℝ, (∀ t, γ t ∈ D) → bhIsFutureTimelikeCurveOn g τ γ univ →
    (¬ ∃ p ∈ D, Tendsto γ atTop (𝓝 p)) → (¬ ∃ p ∈ D, Tendsto γ atBot (𝓝 p)) →
      ∃! t : ℝ, γ t ∈ S

/-- `γ` is an affinely parametrized geodesic of `g` on `s` with velocity `v`:
`γ' = v` and `v'ⁱ = -Γⁱⱼₖ vʲ vᵏ`, derivatives taken within `s`. -/
def bhIsGeodesicOn {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (γ v : ℝ → Fin n → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt γ (v t) s t ∧
    HasDerivWithinAt v (fun i => -∑ j, ∑ k, coordChristoffel g (γ t) i j k * v t j * v t k) s t

/-- `X` generates a `p`-periodic flow preserving `S`: there is `ψ : ℝ → ℝⁿ → ℝⁿ` with, for
`x ∈ S`, `ψ 0 x = x`, `ψ p x = x`, `ψ s x ∈ S` and `∂ₛ ψ s x = X (ψ s x)` for all `s`. -/
def bhIsPeriodicFlowOn {n : ℕ} (X : (Fin n → ℝ) → Fin n → ℝ) (S : Set (Fin n → ℝ)) (p : ℝ) :
    Prop :=
  ∃ ψ : ℝ → (Fin n → ℝ) → Fin n → ℝ, ∀ x ∈ S, ψ 0 x = x ∧ ψ p x = x ∧
    ∀ s : ℝ, ψ s x ∈ S ∧ HasDerivAt (fun r => ψ r x) (X (ψ s x)) s

/-- The Euclidean radius `|x| = √(∑ᵢ xᵢ²)` of `x ∈ ℝⁿ`. -/
def bhEuclidRadius {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  √(∑ i, x i ^ 2)

/-- The spatial radius `ρ = √(x₁² + x₂² + x₃²)` of a spacetime point `x = (x₀, x₁, x₂, x₃)`. -/
def bhSpatialRadius (x : Fin 4 → ℝ) : ℝ :=
  √(x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

/-- The Minkowski metric `η = diag(-1, 1, 1, 1)` in Cartesian coordinates. -/
def bhMinkowski : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![-1, 1, 1, 1]

/-- The Levi-Civita symbol `ε_{ijkl}`: the determinant of the matrix with rows `eᵢ, eⱼ, eₖ, eₗ`,
equal to the sign of the permutation `(i, j, k, l)` and `0` if two indices coincide. -/
def bhLeviCivitaSymbol (i j k l : Fin 4) : ℝ :=
  (Matrix.of ![(Pi.single i 1 : Fin 4 → ℝ), Pi.single j 1, Pi.single k 1, Pi.single l 1]).det

/-- The Hodge dual `(⋆F)ᵢⱼ = ½ √|det G| ε_{ijkl} Fᵏˡ` of a 2-form `F` at a point with metric
matrix `G`, where `Fᵏˡ = (G⁻¹ F G⁻¹)ₖₗ`. -/
def bhHodgeDual (G F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (1 / 2) * √|G.det| *
    ∑ k, ∑ l, bhLeviCivitaSymbol i j k l * (G⁻¹ * F * G⁻¹) k l

/-- The electromagnetic stress combination
`Fᵢₐ Fⱼᵇ gᵃᵇ - ¼ gᵢⱼ Fₐᵦ Fᵃᵇ` at a point with metric matrix `G` and field strength `F`; in
Gaussian units the Einstein–Maxwell equations read `Gᵢⱼ = 2 (Fᵢₐ Fⱼᵃ - ¼ gᵢⱼ F²)`. -/
def bhMaxwellStress (G F : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ∑ a, ∑ b, F i a * F j b * G⁻¹ a b -
    (1 / 4) * G i j * ∑ a, ∑ b, ∑ c, ∑ d, G⁻¹ a c * G⁻¹ b d * F a b * F c d

/-- The field strength `Fᵢⱼ = ∂ᵢ Aⱼ - ∂ⱼ Aᵢ` of a potential covector field `A`. -/
def bhFieldStrength {n : ℕ} (A : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => bhCoordPartial (fun y => A y j) x i - bhCoordPartial (fun y => A y i) x j

/-- The Kerr–Newman function `Δ = r² - 2Mr + a² + Q²`. -/
def bhKerrNewmanDelta (M a Q r : ℝ) : ℝ :=
  r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2

/-- The Kerr–Newman metric in Boyer–Lindquist coordinates `x = (t, r, θ, φ)`, with
`Σ = r² + a² cos²θ` (`kerrSigma`) and `Δ = r² - 2Mr + a² + Q²`:
`g = -((Δ - a² sin²θ)/Σ) dt² - (2a sin²θ (r² + a² - Δ)/Σ) dt dφ
  + (((r² + a²)² - Δ a² sin²θ)/Σ) sin²θ dφ² + (Σ/Δ) dr² + Σ dθ²`. -/
def bhKerrNewmanMetric (M a Q : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let θ := x 2
  let S := kerrSigma a r θ
  let D := bhKerrNewmanDelta M a Q r
  !![-((D - a ^ 2 * sin θ ^ 2) / S), 0, 0, -(a * sin θ ^ 2 * (r ^ 2 + a ^ 2 - D) / S);
     0, S / D, 0, 0;
     0, 0, S, 0;
     -(a * sin θ ^ 2 * (r ^ 2 + a ^ 2 - D) / S), 0, 0,
       ((r ^ 2 + a ^ 2) ^ 2 - D * a ^ 2 * sin θ ^ 2) / S * sin θ ^ 2]

/-- The Kerr–Newman potential covector `A = -(Q r / Σ) (dt - a sin²θ dφ)` in Boyer–Lindquist
coordinates `x = (t, r, θ, φ)`. -/
def bhKerrNewmanPotential (a Q : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![-(Q * x 1 / kerrSigma a (x 1) (x 2)), 0, 0,
    Q * x 1 * a * sin (x 2) ^ 2 / kerrSigma a (x 1) (x 2)]

/-- The spherically symmetric warped-product metric
`g = h_{ab}(x⁰, x¹) dxᵃ dxᵇ + r(x⁰, x¹)² (dθ² + sin²θ dφ²)` on `x = (x⁰, x¹, θ, φ)`, built from a
metric `h` and an area radius `r` on the two-dimensional orbit space. -/
def bhSphericalMetric (h : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (r : (Fin 2 → ℝ) → ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let y : Fin 2 → ℝ := ![x 0, x 1]
  !![h y 0 0, h y 0 1, 0, 0;
     h y 1 0, h y 1 1, 0, 0;
     0, 0, r y ^ 2, 0;
     0, 0, 0, r y ^ 2 * sin (x 2) ^ 2]

/-- **Stationary asymptotically flat black hole spacetime in a chart regular across the future
horizon.** The data are an open region `U ⊆ ℝ⁴` with metric `g`, a time orientation `τ`, a
radius `R` and a set `D`, subject to:
* `g` is a smooth Lorentzian metric on `U` and `τ` a smooth timelike vector field on `U`;
* stationarity: `g` and `U` are invariant under `x₀ ↦ x₀ + s`, so `∂₀` is a Killing field;
* asymptotic flatness with one end: the region `A_R = {ρ > R}` (`ρ` the spatial radius) lies in
  `U`, `gᵢⱼ - ηᵢⱼ = O(1/ρ)` and `∂ₖ gᵢⱼ = O(1/ρ²)` as `ρ → ∞` uniformly in `x₀`, and `∂₀` is
  future timelike on `A_R`;
* `D = I⁺(A_R; U) ∩ I⁻(A_R; U)` is the domain of outer communications, globally hyperbolic
  (it has a Cauchy surface), and the event horizon `∂D ∩ U` is nonempty with compact
  cross-section `∂D ∩ U ∩ {x₀ = 0}`. -/
structure bhStationaryBlackHole where
  /-- The coordinate region. -/
  U : Set (Fin 4 → ℝ)
  /-- The metric components. -/
  g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  /-- The time orientation. -/
  τ : (Fin 4 → ℝ) → Fin 4 → ℝ
  /-- The radius of the asymptotic region. -/
  R : ℝ
  /-- The domain of outer communications. -/
  D : Set (Fin 4 → ℝ)
  lorentzian : bhIsSmoothLorentzianOn g U
  τ_smooth : ∀ i, ContDiffOn ℝ ∞ (fun x => τ x i) U
  τ_timelike : ∀ x ∈ U, bhMetricPair (g x) (τ x) (τ x) < 0
  stationary : ∀ (x : Fin 4 → ℝ) (s : ℝ), g (x + s • Pi.single 0 1) = g x
  U_stationary : ∀ x ∈ U, ∀ s : ℝ, x + s • Pi.single 0 1 ∈ U
  asymptotic_subset : {x | R < bhSpatialRadius x} ⊆ U
  asymptoticallyFlat : ∀ i j, (fun x => g x i j - bhMinkowski i j) =O[comap bhSpatialRadius atTop]
    (fun x => (bhSpatialRadius x)⁻¹)
  asymptoticallyFlat_deriv : ∀ i j k, (fun x => bhCoordPartial (fun y => g y i j) x k)
    =O[comap bhSpatialRadius atTop] (fun x => (bhSpatialRadius x ^ 2)⁻¹)
  future_asymptotic : ∀ x, R < bhSpatialRadius x →
    bhMetricPair (g x) (Pi.single 0 1) (Pi.single 0 1) < 0 ∧
      bhMetricPair (g x) (Pi.single 0 1) (τ x) < 0
  D_eq : D = bhChronoFuture g τ U {x | R < bhSpatialRadius x} ∩
    bhChronoPast g τ U {x | R < bhSpatialRadius x}
  globallyHyperbolic : ∃ S, bhIsCauchySurfaceIn g τ D S
  horizon_nonempty : (frontier D ∩ U).Nonempty
  horizon_compact : IsCompact (frontier D ∩ U ∩ {x | x 0 = 0})

/-- The Riemannian distance `d_{h, O}(p, q)` of a metric `h` restricted to `O ⊆ ℝⁿ`: the infimum
in `[0, ∞]` of the lengths `∫₀¹ √(h(γ', γ')) dt` of `C¹` curves `γ : [0, 1] → O` from `p` to `q`. -/
def bhRiemDist {n : ℕ} (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (O : Set (Fin n → ℝ))
    (p q : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → Fin n → ℝ) (_ : ContDiffOn ℝ 1 γ (Icc 0 1)) (_ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ O)
    (_ : γ 0 = p) (_ : γ 1 = q),
    ENNReal.ofReal (∫ t in (0 : ℝ)..1,
      √(bhMetricPair (h (γ t)) (derivWithin γ (Icc 0 1) t) (derivWithin γ (Icc 0 1) t)))

/-- The diameter `sup_{p, q ∈ C} d_{h, O}(p, q)` of a set `C` for the Riemannian distance of `h`
restricted to `O`. -/
def bhRiemDiam {n : ℕ} (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (O : Set (Fin n → ℝ))
    (C : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨆ (p ∈ C) (q ∈ C), bhRiemDist h O p q

/-- The two-dimensional Hausdorff measure of `E` for the Riemannian distance of `h` on `O`:
`𝓗²(E) = sup_{δ > 0} inf { ∑ᵢ (π/4) diam(Cᵢ)² : E ⊆ ⋃ᵢ Cᵢ, diam(Cᵢ) ≤ δ }`, normalized so that
it is the area of smooth surfaces. -/
def bhHausdorffArea {n : ℕ} (h : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (O : Set (Fin n → ℝ))
    (E : Set (Fin n → ℝ)) : ℝ≥0∞ :=
  ⨆ (δ : ℝ≥0∞) (_ : 0 < δ), ⨅ (C : ℕ → Set (Fin n → ℝ)) (_ : E ⊆ ⋃ i, C i)
    (_ : ∀ i, bhRiemDiam h O (C i) ≤ δ), ∑' i, ENNReal.ofReal (π / 4) * bhRiemDiam h O (C i) ^ 2

/-- The squared Sobolev norm `‖f‖²_{H^N(A)} = ∑_{k ≤ N} ∫_A ‖D^k f(y)‖² dy` of `f : ℝ³ → ℝ` on
`A ⊆ ℝ³`. -/
def bhSobolevNormSq (N : ℕ) (A : Set (Fin 3 → ℝ)) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), ∫ y in A, ‖iteratedFDeriv ℝ k f y‖ ^ 2

/-- The point `(t_*, y) ∈ ℝ⁴` of time `t_*` over the spatial point `y ∈ ℝ³`. -/
def bhSpacetimePoint (t : ℝ) (y : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![t, y 0, y 1, y 2]

/-- The first fundamental form `hᵢⱼ = gᵢ₊₁,ⱼ₊₁` induced by `g` on `{x₀ = 0}` at `y ∈ ℝ³`. -/
def bhInducedMetricSlice (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => g (bhSpacetimePoint 0 y) i.succ j.succ

/-- The second fundamental form `kᵢⱼ = g(∇_{∂ᵢ} n, ∂ⱼ) = N Γ⁰ᵢⱼ` of `{x₀ = 0}` at `y ∈ ℝ³`, for
the future unit normal `n = -N dx₀` with lapse `N = (-g⁰⁰)^{-1/2}`. -/
def bhInducedSecondFFSlice (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (y : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => (√(-(g (bhSpacetimePoint 0 y))⁻¹ 0 0))⁻¹ *
    coordChristoffel g (bhSpacetimePoint 0 y) 0 i.succ j.succ

end WantedExt.Physics.BlackHoles
