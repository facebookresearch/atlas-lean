/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Riemannian.Laplacian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

noncomputable section

namespace WantedExt.Biology.ConcentrationDependentDomainEvolutionWanted

open scoped Manifold ContDiff
open Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def spatialDerivative {n : ℕ} (v : Space n → ℝ) (i : Fin n) (X : Space n) : ℝ :=
  fderiv ℝ v X (EuclideanSpace.single i 1)

def materialDerivative {n : ℕ} (x : ℝ → Space n → Space n)
    (t : ℝ) (X : Space n) (i : Fin n) : Space n :=
  fderiv ℝ (x t) X (EuclideanSpace.single i 1)

def jacobian {n : ℕ} (x : ℝ → Space n → Space n)
    (t : ℝ) (X : Space n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => materialDerivative x t X j i

def metric {n : ℕ} (x : ℝ → Space n → Space n)
    (t : ℝ) (X : Space n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => inner ℝ (materialDerivative x t X i) (materialDerivative x t X j)

def density {n : ℕ} (x : ℝ → Space n → Space n) (t : ℝ) (X : Space n) : ℝ :=
  Real.sqrt |(metric x t X).det|

/-- Ambient extensions are used only near the compact material domain and its image. -/
structure Data (n m : ℕ) where
  reference : Set (Space n)
  x : ℝ → Space n → Space n
  inverse : ℝ → Space n → Space n
  u : ℝ → Space n → Fin m → ℝ
  definingFunction : ℝ → Space n → ℝ

def domain {n m : ℕ} (d : Data n m) (t : ℝ) : Set (Space n) :=
  d.x t '' d.reference

def velocity {n m : ℕ} (d : Data n m) (t : ℝ) (z : Space n) : Space n :=
  deriv (fun s => d.x s (d.inverse t z)) t

def divergence {n : ℕ} (a : Space n → Space n) (z : Space n) : ℝ :=
  ∑ i, fderiv ℝ (fun y => a y i) z (EuclideanSpace.single i 1)

/-- The physical Euclidean Laplacian, pulled back by the material map. -/
def pulledLaplacian {n m : ℕ} (d : Data n m) (t : ℝ)
    (v : Space n → ℝ) (X : Space n) : ℝ :=
  Manifold.laplacian 𝓘(ℝ, Space n) (fun z => v (d.inverse t z)) (d.x t X)

/-- A smooth, orientation-preserving material parametrization, initially the identity,
with a smooth inverse near its image and regular level-set descriptions of the boundary. -/
def Regular {n m : ℕ} (d : Data n m) (T : ℝ) : Prop :=
  IsCompact d.reference ∧ d.reference.Nonempty ∧
  d.reference = closure (interior d.reference) ∧
  (∀ X ∈ d.reference, d.x 0 X = X) ∧
  (∀ t ∈ Icc 0 T, ∀ X ∈ d.reference,
    ContDiffAt ℝ ∞ (Function.uncurry d.x) (t, X) ∧
    ContDiffAt ℝ ∞ (Function.uncurry d.inverse) (t, d.x t X) ∧
    (∀ k : Fin m, DifferentiableAt ℝ (fun s => d.u s X k) t ∧
      ContDiffAt ℝ 2 (fun Y => d.u t Y k) X) ∧
    d.inverse t (d.x t X) = X ∧ 0 < (jacobian d.x t X).det) ∧
  (∀ t ∈ Icc 0 T,
    domain d t = {z | d.definingFunction t z ≤ 0} ∧
    (∀ z ∈ domain d t, ContDiffAt ℝ ∞ (d.definingFunction t) z) ∧
    (∀ z ∈ frontier (domain d t), gradient (d.definingFunction t) z ≠ 0))

def NoFlux {n m : ℕ} (d : Data n m) (T : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z ∈ frontier (domain d t), ∀ k : Fin m,
    inner ℝ (gradient (fun y => d.u t (d.inverse t y) k) z)
      (gradient (d.definingFunction t) z) = 0

/-- Local mass balance per unit reference volume, including diffusion and reactions. -/
def MassBalance {n m : ℕ} (d : Data n m) (T : ℝ)
    (D : Fin m → ℝ) (f : (Fin m → ℝ) → Fin m → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ X ∈ interior d.reference, ∀ k : Fin m,
    deriv (fun s => density d.x s X * d.u s X k) t =
      density d.x t X *
        (D k * pulledLaplacian d t (fun Y => d.u t Y k) X + f (d.u t X) k)

def GrowthLaw {n m : ℕ} (d : Data n m) (T : ℝ)
    (S : ℝ → (Fin m → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ X ∈ d.reference,
    deriv (fun s => Real.log (density d.x s X)) t = S t (d.u t X)

def line (y : ℝ) : Space 1 := EuclideanSpace.single 0 y

def position {m : ℕ} (d : Data 1 m) (t y : ℝ) : ℝ := d.x t (line y) 0

def concentrations {m : ℕ} (d : Data 1 m) (t y : ℝ) : Fin m → ℝ :=
  d.u t (line y)

/-- Conservation of morphogen mass on a compact smooth evolving domain gives the
reaction–diffusion equation with dilution by the local volume-growth rate. The physical
Euclidean `Manifold.laplacian`, pulled back by the material map, has the metric coordinate
formula with `G = (Dx)ᵀ Dx`, `H = G⁻¹` and `μ = sqrt |det G|`.

The one-dimensional refinement reconstructs material points from the growth law. Its
fixed left endpoint is the origin convention in the source's integral formula. In higher
dimensions the density does not determine the metric; the irrotational flow with explicit
zero Dirichlet potential supplies the Poisson/material-motion closure. Zero Dirichlet
data imply normal boundary velocity, while normal velocity alone allows different
constants on different boundary components. Concentration-independent rates recover
prescribed volume growth. Smooth ambient extensions express classical solutions; initial
material coordinates are normalized by `x(0,X) = X`.

Source: A. L. Krause, E. A. Gaffney and B. J. Walker, "Concentration-Dependent Domain
Evolution in Reaction–Diffusion Systems", Bulletin of Mathematical Biology (2023),
Section 2, equations (1)–(15), https://doi.org/10.1007/s11538-022-01115-2. -/
public theorem_wanted concentrationDependentDomainEvolution
    (m : ℕ) (T : ℝ) (D : Fin m → ℝ)
    (f : (Fin m → ℝ) → Fin m → ℝ) (S : ℝ → (Fin m → ℝ) → ℝ)
    (hm : 0 < m) (hT : 0 < T) :
    (∀ (n : ℕ) (_hn : 0 < n) (d : Data n m),
      Regular d T → NoFlux d T → MassBalance d T D f → GrowthLaw d T S →
      (∀ X ∈ d.reference, density d.x 0 X = 1) ∧
      (∀ t ∈ Icc 0 T, ∀ X ∈ interior d.reference,
        divergence (velocity d t) (d.x t X) =
          deriv (fun s => Real.log (density d.x s X)) t ∧
        divergence (velocity d t) (d.x t X) = S t (d.u t X) ∧
        (∀ k : Fin m, deriv (fun s => d.u s X k) t =
          D k * pulledLaplacian d t (fun Y => d.u t Y k) X -
            d.u t X k * divergence (velocity d t) (d.x t X) + f (d.u t X) k) ∧
        (∀ v : Space n → ℝ, ContDiffAt ℝ 2 v X →
          pulledLaplacian d t v X = (density d.x t X)⁻¹ *
            ∑ i, ∑ j, spatialDerivative
              (fun Y => density d.x t Y * (metric d.x t Y)⁻¹ i j *
                spatialDerivative v j Y) i X)) ∧
      (∀ t ∈ Icc 0 T, ∀ X ∈ d.reference,
        density d.x t X = Real.exp (∫ s in 0..t, S s (d.u s X))) ∧
      (∀ (σ : ℝ → ℝ), (∀ t ∈ Icc 0 T, ∀ v, S t v = σ t) →
        ∀ t ∈ Icc 0 T, ∀ X ∈ interior d.reference,
          density d.x t X = Real.exp (∫ s in 0..t, σ s) ∧
          ∀ k : Fin m, deriv (fun s => d.u s X k) t =
            D k * pulledLaplacian d t (fun Y => d.u t Y k) X -
              d.u t X k * σ t + f (d.u t X) k) ∧
      (2 ≤ n → ∀ (φ : ℝ → Space n → ℝ),
        (∀ t ∈ Icc 0 T, ∀ z ∈ domain d t, ContDiffAt ℝ 2 (φ t) z) →
        (∀ t ∈ Icc 0 T, ∀ z ∈ domain d t, velocity d t z = gradient (φ t) z) →
        (∀ t ∈ Icc 0 T, ∀ z ∈ frontier (domain d t), φ t z = 0) →
        (∀ t ∈ Icc 0 T, ∀ X ∈ interior d.reference,
          Manifold.laplacian 𝓘(ℝ, Space n) (φ t) (d.x t X) = S t (d.u t X) ∧
          deriv (fun s => d.x s X) t = gradient (φ t) (d.x t X) ∧
          deriv (fun s => d.x s X) t =
            ∑ i, ∑ j, ((metric d.x t X)⁻¹ i j *
              spatialDerivative (fun Y => φ t (d.x t Y)) j X) •
                materialDerivative d.x t X i) ∧
        (∀ t ∈ Icc 0 T, ∀ z ∈ frontier (domain d t), ∀ v : Space n,
          fderiv ℝ (d.definingFunction t) z v = 0 →
            inner ℝ (velocity d t z) v = 0))) ∧
    (∀ (d : Data 1 m) (L : ℝ), 0 < L →
      d.reference = line '' Icc 0 L → Regular d T → NoFlux d T →
      MassBalance d T D f → GrowthLaw d T S →
      (∀ t ∈ Icc 0 T, position d t 0 = 0) →
      (∀ t ∈ Icc 0 T, ∀ y ∈ Icc 0 L,
        density d.x t (line y) = deriv (position d t) y ∧
        metric d.x t (line y) 0 0 = density d.x t (line y) ^ 2 ∧
        (metric d.x t (line y))⁻¹ 0 0 = (density d.x t (line y) ^ 2)⁻¹ ∧
        deriv (fun s => Real.log (density d.x s (line y))) t =
          S t (concentrations d t y) ∧
        position d t y = ∫ z in 0..y,
          Real.exp (∫ s in 0..t, S s (concentrations d s z))) ∧
      (∀ t ∈ Icc 0 T, ∀ y ∈ Ioo 0 L, ∀ k : Fin m,
        deriv (fun s => concentrations d s y k) t =
          D k / density d.x t (line y) *
            deriv (fun z => (density d.x t (line z))⁻¹ *
              deriv (fun w => concentrations d t w k) z) y -
                concentrations d t y k * S t (concentrations d t y) +
                  f (concentrations d t y) k) ∧
      (∀ t ∈ Icc 0 T, domain d t = line '' Icc 0 (position d t L)) ∧
      (∀ t ∈ Icc 0 T, ∀ k : Fin m,
        deriv (fun y => concentrations d t y k) 0 = 0 ∧
        deriv (fun y => concentrations d t y k) L = 0)) ∧
    (∀ (n : ℕ), 2 ≤ n →
      ∃ x y : ℝ → Space n → Space n,
        ContDiff ℝ ∞ (Function.uncurry x) ∧ ContDiff ℝ ∞ (Function.uncurry y) ∧
        (∀ X, x 0 X = X ∧ y 0 X = X) ∧
        (∀ t, Function.Bijective (x t) ∧ Function.Bijective (y t)) ∧
        (∀ t X, density x t X = 1 ∧ density y t X = 1) ∧
        metric x 1 0 ≠ metric y 1 0) ∧
    (∀ (x : ℝ → Space 2 → Space 2) (t : ℝ) (X : Space 2),
      (jacobian x t X).det ≠ 0 →
      let A := inner ℝ (materialDerivative x t X 0) (materialDerivative x t X 0)
      let B := inner ℝ (materialDerivative x t X 0) (materialDerivative x t X 1)
      let C := inner ℝ (materialDerivative x t X 1) (materialDerivative x t X 1)
      let δ := A * C - B ^ 2
      metric x t X = !![A, B; B, C] ∧
      density x t X = Real.sqrt δ ∧
      (metric x t X)⁻¹ = !![C / δ, -B / δ; -B / δ, A / δ]) ∧
    (∃ φ : Space 2 → ℝ,
      (∀ z : Space 2, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 → ContDiffAt ℝ ∞ φ z) ∧
      (∀ z : Space 2, ‖z‖ = 1 → φ z = 0) ∧
      (∀ z : Space 2, ‖z‖ = 2 → φ z = Real.log 2) ∧
      Real.log 2 ≠ 0 ∧
      (∀ z : Space 2, (‖z‖ = 1 ∨ ‖z‖ = 2) → ∀ v : Space 2,
        inner ℝ z v = 0 → inner ℝ (gradient φ z) v = 0))

end WantedExt.Biology.ConcentrationDependentDomainEvolutionWanted
