/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import MathlibExt.Geometry.Manifold.RiemannSurfaceGenus

/-! # Regular Eynard–Orantin spectral curves -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace WantedExt.AlgebraicGeometry.EynardOrantinSpectralCurve

universe u

/-- `coordinateFunction f e z` is `f (e.symm z)` read in `ℂ`, with `∞` sent to the junk
value `0` via `OnePoint.elim 0 id`. Outside `e.target` the value is junk. The value at a pole
is discarded when computing meromorphic orders. `OnePoint ℂ` represents the projective line,
as in `OnePoint.equivProjectivization`. -/
def coordinateFunction {S : Type u} [TopologicalSpace S]
    (f : S → OnePoint ℂ) (e : OpenPartialHomeomorph S ℂ) : ℂ → ℂ :=
  fun z ↦ (f (e.symm z)).elim 0 id

/-- Meromorphic maps to the projective line, specified by their scalar meromorphic germs.
Nonnegative order uses the holomorphic value; negative order uses the point at infinity. -/
def IsMeromorphicMap {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (f : S → OnePoint ℂ) : Prop :=
  ∀ e ∈ atlas ℂ S, ∀ a ∈ e.source, ∃ g : ℂ → ℂ,
    MeromorphicAt g (e a) ∧
    (∀ᶠ z in 𝓝[≠] (e a), f (e.symm z) = (g z : OnePoint ℂ)) ∧
    ((0 ≤ meromorphicOrderAt g (e a) ∧ AnalyticAt ℂ g (e a) ∧
        f a = (g (e a) : OnePoint ℂ)) ∨
      (meromorphicOrderAt g (e a) < 0 ∧ f a = OnePoint.infty))

/-- Zeros of the meromorphic differential `dx`, detected in source charts. Positive order
includes a locally zero differential; the simple-zero condition excludes that case. -/
def ramificationLocus {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (x : S → OnePoint ℂ) : Set S :=
  {a | ∃ e ∈ atlas ℂ S, a ∈ e.source ∧
    0 < meromorphicOrderAt (deriv (coordinateFunction x e)) (e a)}

/-- A family of chart-indexed coefficient functions. `B e₁ e₂ (z₁, z₂)` is meant as the
coefficient of `dz₁ dz₂` in the charts `e₁, e₂`. No compatibility is imposed here;
`IsFundamentalBidifferential` imposes the tensor overlap law that makes it a section. -/
abbrev Bidifferential (S : Type u) [TopologicalSpace S] :=
  OpenPartialHomeomorph S ℂ → OpenPartialHomeomorph S ℂ → (ℂ × ℂ) → ℂ

/-- A symmetric fundamental bidifferential. The overlap law is the tensor transformation law.
Analyticity off the diagonal and an analytic remainder after subtracting the normalized double
pole specify a meromorphic section of `K_S ⊠ K_S(2Δ)`; diagonal coefficient values are
immaterial. -/
def IsFundamentalBidifferential {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (B : Bidifferential S) : Prop :=
  (∀ e₁ ∈ atlas ℂ S, ∀ e₂ ∈ atlas ℂ S,
    ∀ f₁ ∈ atlas ℂ S, ∀ f₂ ∈ atlas ℂ S,
    ∀ p ∈ e₁.source ∩ f₁.source, ∀ q ∈ e₂.source ∩ f₂.source, p ≠ q →
      B e₁ e₂ (e₁ p, e₂ q) = B f₁ f₂ (f₁ p, f₂ q) *
        deriv (fun z ↦ f₁ (e₁.symm z)) (e₁ p) *
        deriv (fun z ↦ f₂ (e₂.symm z)) (e₂ q)) ∧
  (∀ e₁ ∈ atlas ℂ S, ∀ e₂ ∈ atlas ℂ S,
    ∀ p ∈ e₁.source, ∀ q ∈ e₂.source, p ≠ q →
      B e₁ e₂ (e₁ p, e₂ q) = B e₂ e₁ (e₂ q, e₁ p)) ∧
  (∀ e₁ ∈ atlas ℂ S, ∀ e₂ ∈ atlas ℂ S,
    ∀ p ∈ e₁.source, ∀ q ∈ e₂.source, p ≠ q →
      AnalyticAt ℂ (B e₁ e₂) (e₁ p, e₂ q)) ∧
  (∀ e ∈ atlas ℂ S, ∀ a ∈ e.source, ∃ h : (ℂ × ℂ) → ℂ,
    AnalyticAt ℂ h (e a, e a) ∧
      ∀ᶠ z in 𝓝 (e a, e a), z.1 ≠ z.2 →
        B e e z = ((z.1 - z.2) ^ 2)⁻¹ + h z)

/-- A nonidentity holomorphic involution on an open neighborhood, fixing `a` and preserving `x`.
The map is extended outside `U` only to use the ambient manifold API; nonidentity is a germ
condition, and no property is imposed on its extension. -/
def IsLocalGaloisInvolution {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (x : S → OnePoint ℂ) (a : S) (U : Set S) (σ : S → S) : Prop :=
  IsOpen U ∧ a ∈ U ∧ MapsTo σ U U ∧
    MDifferentiableOn (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) σ U ∧
    σ a = a ∧ (∀ z ∈ U, σ (σ z) = z ∧ x (σ z) = x z) ∧
    ¬ (σ =ᶠ[𝓝 a] id)

/-- **Regular Eynard–Orantin spectral curve.** Construct the predicate on quadruples
`(S, x, y, B)` with exactly the following characterization: `S` is a Hausdorff, second-countable
complex Riemann surface, `x` and `y` are meromorphic maps to the projective line, the zero locus
of `dx` is finite with simple zeros, and `dy` is nonzero there. At each such point there is a
nonidentity local holomorphic involution fixing that point and preserving `x`, unique as a germ
among such involutions. The symmetric
bidifferential `B = ω₀,₂` is holomorphic off the diagonal and has expansion
`((z₁ - z₂)⁻² + O(1)) dz₁ dz₂`, with holomorphic remainder. The local orders also record quadratic
ramification and the double zero of `(y - y ∘ σ) dx`.

No compactness, connectedness, or nonemptiness is required. The finite values and holomorphic
representatives of `x` and `y` at ramification points make the differential evaluations precise.
The genus prerequisite is imported, but its compactness and connectedness assumptions are not
imposed on this definition.

Sources: B. Eynard and N. Orantin, *Invariants of algebraic curves and topological expansion*,
Commun. Number Theory Phys. 1 (2007), §4.1, Definition 4.1,
https://doi.org/10.4310/CNTP.2007.v1.n2.a4; B. Eynard, *Counting Surfaces*, Progress in Mathematical
Physics 70 (2016), Chapter 5, §5.1, https://doi.org/10.1007/978-3-7643-8797-6. -/
public def_wanted regularSpectralCurve
    (S : Type u) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace ℂ S] [IsManifold (modelWithCornersSelf ℂ ℂ) ω S] :
    {regular : (S → OnePoint ℂ) → (S → OnePoint ℂ) → Bidifferential S → Prop //
      ∀ x y B, regular x y B ↔
        IsMeromorphicMap x ∧ IsMeromorphicMap y ∧
        (ramificationLocus x).Finite ∧
        (∀ a ∈ ramificationLocus x, ∀ e ∈ atlas ℂ S, a ∈ e.source →
          x a ≠ OnePoint.infty ∧ y a ≠ OnePoint.infty ∧
          AnalyticAt ℂ (coordinateFunction x e) (e a) ∧
          AnalyticAt ℂ (coordinateFunction y e) (e a) ∧
          meromorphicOrderAt (deriv (coordinateFunction x e)) (e a) = (1 : ℤ) ∧
          deriv (coordinateFunction y e) (e a) ≠ 0 ∧
          meromorphicOrderAt (fun z ↦ coordinateFunction x e z -
            coordinateFunction x e (e a)) (e a) = (2 : ℤ)) ∧
        (∀ a ∈ ramificationLocus x, ∃ U σ,
          IsLocalGaloisInvolution x a U σ ∧
          (∀ V τ, IsLocalGaloisInvolution x a V τ → σ =ᶠ[𝓝 a] τ) ∧
          (∀ e ∈ atlas ℂ S, a ∈ e.source →
            meromorphicOrderAt (fun z ↦
              (coordinateFunction y e z - (y (σ (e.symm z))).elim 0 id) *
                deriv (coordinateFunction x e) z) (e a) = (2 : ℤ))) ∧
        IsFundamentalBidifferential B}

end WantedExt.AlgebraicGeometry.EynardOrantinSpectralCurve
