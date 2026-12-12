/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped Manifold ContDiff Matrix.Norms.Elementwise

noncomputable section

namespace Lorentzian.Spacetime.HarmonicGauge

abbrev Index (n : ℕ) := Fin (n + 1)

abbrev CoordinateSpace (n : ℕ) := Index n → ℝ

abbrev MetricMatrix (n : ℕ) := Matrix (Index n) (Index n) ℝ

abbrev JetIndex (n : ℕ) := Index n × Index n × Index n

abbrev QuadraticCoefficients (n : ℕ) :=
  MetricMatrix n → JetIndex n → JetIndex n → MetricMatrix n

def coordPartial {n : ℕ} (f : CoordinateSpace n → ℝ) (i : Index n)
    (x : CoordinateSpace n) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def coordinateVector {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CoordinateSpace n) M]
    (c : OpenPartialHomeomorph M (CoordinateSpace n)) (x : CoordinateSpace n)
    (i : Index n) : TangentSpace 𝓘(ℝ, CoordinateSpace n) (c.symm x) :=
  mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) c.symm x (Pi.single i 1)

def metricComponents {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (CoordinateSpace n) M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    (S : Spacetime 𝓘(ℝ, CoordinateSpace n) M)
    (c : OpenPartialHomeomorph M (CoordinateSpace n))
    (x : CoordinateSpace n) : MetricMatrix n :=
  fun i j ↦ S.g (c.symm x) (coordinateVector c x i) (coordinateVector c x j)

def christoffel {n : ℕ} (g : CoordinateSpace n → MetricMatrix n)
    (k i j : Index n) (x : CoordinateSpace n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (g x)⁻¹ k l *
    (coordPartial (fun y ↦ g y j l) i x + coordPartial (fun y ↦ g y i l) j x -
      coordPartial (fun y ↦ g y i j) l x)

def gamma {n : ℕ} (g : CoordinateSpace n → MetricMatrix n)
    (k : Index n) (x : CoordinateSpace n) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * christoffel g k a b x

def wave {n : ℕ} (g : CoordinateSpace n → MetricMatrix n)
    (f : CoordinateSpace n → ℝ) (x : CoordinateSpace n) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b *
    (coordPartial (fun y ↦ coordPartial f b y) a x -
      ∑ k, christoffel g k a b x * coordPartial f k x)

def principalPart {n : ℕ} (g : CoordinateSpace n → MetricMatrix n)
    (x : CoordinateSpace n) (i j : Index n) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b *
    coordPartial (fun y ↦ coordPartial (fun z ↦ g z i j) b y) a x

def quadraticRemainder {n : ℕ} (C : QuadraticCoefficients n)
    (g : CoordinateSpace n → MetricMatrix n) (x : CoordinateSpace n)
    (i j : Index n) : ℝ :=
  ∑ p, ∑ q, C (g x) p q i j *
    coordPartial (fun y ↦ g y p.2.1 p.2.2) p.1 x *
    coordPartial (fun y ↦ g y q.2.1 q.2.2) q.1 x

end Lorentzian.Spacetime.HarmonicGauge

namespace Lorentzian.Spacetime

open HarmonicGauge

/-- **Harmonic-gauge decomposition of the Ricci tensor.** On a smooth Lorentzian spacetime
of dimension `n + 1`, in every smooth coordinate chart with smooth inverse, write `gᵢⱼ` for
the metric components, `gᵃᵇ` for their matrix inverse, and
`Γᵏ = gᵃᵇ Γᵏₐᵦ = -□g xᵏ`, where `□g f = gᵃᵇ(∂ₐ∂ᵦ f - Γᵏₐᵦ ∂ₖ f)`.
With the curvature convention `R(X,Y)Z = ∇X∇Y Z - ∇Y∇X Z - ∇[X,Y]Z`,
`Ricᵢⱼ = -(1/2) gᵃᵇ ∂ₐ∂ᵦ gᵢⱼ + (1/2)(gᵢₖ ∂ⱼ Γᵏ + gⱼₖ ∂ᵢ Γᵏ) + Qᵢⱼ`.
There are universal coefficients, smooth on the invertible metric matrices, such that
`Qᵢⱼ = ∑ₚ,ᵩ C(g)ₚᵩᵢⱼ (∂ₚ₁ gₚ₂ₚ₃)(∂ᵩ₁ gᵩ₂ᵩ₃)`; thus the remainder depends only on
the metric and is homogeneous quadratic in its first derivatives. The metric components
are smooth and invertible on the coordinate domain. The common diagonal principal symbol
`gᵃᵇ ξₐ ξᵦ` has signature `(-,+,…,+)`, expressed by a linear change of cotangent coordinates.
If `Γᵏ = 0` throughout the coordinate domain, the vacuum equations `Ricᵢⱼ = 0` are equivalent
to the diagonal quasilinear hyperbolic system `gᵃᵇ ∂ₐ∂ᵦ gᵢⱼ = 2 Qᵢⱼ`.

Sources: Fourès-Bruhat, *Acta Mathematica* 88 (1952), §§IV–V,
https://doi.org/10.1007/BF02392131; Ringström, *The Cauchy Problem in General Relativity*
(2009), Chapter 14, §§14.2–14.3, Lemmas 14.3 and 14.5, https://doi.org/10.4171/053;
Choquet-Bruhat, *General Relativity and the Einstein Equations* (2009), Chapter VI, §§6–7,
https://doi.org/10.1093/acprof:oso/9780199230723.001.0001. -/
theorem_wanted ricci_harmonicGauge_decomposition (n : ℕ) :
    ∃ C : QuadraticCoefficients n,
      ContDiffOn ℝ ∞ C {A : MetricMatrix n | A.det ≠ 0} ∧
      ∀ (M : Type*) [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
        [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
        (S : Spacetime 𝓘(ℝ, CoordinateSpace n) M)
        (c : OpenPartialHomeomorph M (CoordinateSpace n))
        (hchart : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c c.source)
        (hinverse : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞
          c.symm c.target),
        let g := metricComponents S c
        ContDiffOn ℝ ∞ g c.target ∧
        (∀ x ∈ c.target, (g x).det ≠ 0) ∧
        (∀ x ∈ c.target, ∀ k : Index n, gamma g k x = -wave g (fun y ↦ y k) x) ∧
        (∀ x ∈ c.target, ∀ i j : Index n,
          S.ricci (c.symm x) (coordinateVector c x i) (coordinateVector c x j) =
            -(1 / 2 : ℝ) * principalPart g x i j +
              (1 / 2 : ℝ) * ∑ k, (g x i k * coordPartial (gamma g k) j x +
                g x j k * coordPartial (gamma g k) i x) + quadraticRemainder C g x i j) ∧
        (∀ x ∈ c.target, ∃ L : CoordinateSpace n ≃L[ℝ] CoordinateSpace n,
          ∀ ξ : CoordinateSpace n,
            (∑ a, ∑ b, (g x)⁻¹ a b * ξ a * ξ b) =
              -(L ξ 0) ^ 2 + ∑ i : Fin n, (L ξ i.succ) ^ 2) ∧
        ((∀ x ∈ c.target, ∀ k : Index n, gamma g k x = 0) →
          ((∀ x ∈ c.target, ∀ i j : Index n,
            S.ricci (c.symm x) (coordinateVector c x i) (coordinateVector c x j) = 0) ↔
          (∀ x ∈ c.target, ∀ i j : Index n,
            principalPart g x i j = 2 * quadraticRemainder C g x i j)))

end Lorentzian.Spacetime
