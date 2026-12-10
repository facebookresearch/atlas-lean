/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.Combination

@[expose] public section

namespace MathlibExt.Analysis.ShapeRegularAffineScalingWanted

open Affine
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (weakDerivNorm multiIndices MemSobolevOn)

noncomputable def simplexSet {d : ℕ} (S : Simplex ℝ (E d) d) : Set (E d) :=
  convexHull ℝ (Set.range S.points)

noncomputable def sobolevSeminorm {d : ℕ} (m : ℕ) (p : ℝ≥0∞) (U : Set (E d))
    (v : E d → ℝ) : ℝ≥0∞ :=
  ∑ α ∈ (multiIndices d m).filter (fun α => ∑ i, α i = m),
    weakDerivNorm U p α v

def IsShapeRegular {d : ℕ} [NeZero d] (𝒯 : Set (Set (Simplex ℝ (E d) d)))
    (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ 𝒯_h ∈ 𝒯, ∀ S ∈ 𝒯_h, 0 < S.inradius ∧
    Metric.diam (simplexSet S) / S.inradius ≤ σ

/-- **Shape-regular triangulations and affine reference-element Sobolev scaling.** Let `d ≥ 1`
(`[NeZero d]`) and write `simplexSet S = convexHull ℝ (Set.range S.points)` for the filled simplex,
`Metric.diam` for its diameter, and `S.inradius` (Mathlib's insphere radius) for the inradius
(radius of the largest inscribed ball). Let `F x = e x + b` with `e : (E d) ≃L[ℝ] (E d)` and
`b : E d` map a reference `d`-simplex `S_hat` in `E d` with `0 < S_hat.inradius` bijectively onto a
`d`-simplex `S` with `0 < S.inradius` (`Set.BijOn`), so `e` is `B_T`, `e.symm` is `B_T⁻¹`,
`‖e.toContinuousLinearMap‖` and `‖e.symm.toContinuousLinearMap‖` are the spectral norms `‖B_T‖₂`
and `‖B_T⁻¹‖₂`, and `|LinearMap.det (e.toLinearEquiv.toLinearMap)|` is `|det B_T|`. For `m : ℕ`
(`m ≥ 0`), `1 ≤ p : ℝ≥0∞` (`p ≤ ∞` automatic), and `v ∈ W^{m,p}(S)` (`MemSobolevOn`), with
`v̂ x = v (e x + b)` (`v ∘ F_T`) and exact-order seminorm
`sobolevSeminorm m p U v = ∑_{|α| = m} ‖D^α v‖_{L^p(U)}` (`weakDerivNorm` over the
`multiIndices` of exact order `m`): then `v̂ ∈ W^{m,p}(S_hat)`, and with a constant `C = C(m, d)`
(`∃ C` before `S_hat`, `p`, `S`, `e`, `b`, `v`, so depending only on `m` and `d`)
`|v|_{W^{m,p}(S)} ≤ C ‖B_T⁻¹‖₂^m |det B_T|^{1/p} |v̂|_{W^{m,p}(S_hat)}` and symmetrically
`|v̂|_{W^{m,p}(S_hat)} ≤ C ‖B_T‖₂^m |det B_T|^{-1/p} |v|_{W^{m,p}(S)}`, where `|det|^{1/p}` is
`(ENNReal.ofReal |det|) ^ ((p.toReal)⁻¹ : ℝ)` (so `1` for `p = ∞`) and `|det|^{-1/p}` uses the
negated exponent. Moreover `‖B_T‖₂ ≤ h_T / (2 hat_ρ)` and `‖B_T⁻¹‖₂ ≤ hat_h / (2 ρ_T)` (Ciarlet
writes `h_T / hat_ρ_C` with the inscribed-ball diameter `hat_ρ_C = 2 hat_ρ`). A family `𝒯` of
triangulations (a set of sets of simplices, the `{𝒯_h}`) is shape regular (`IsShapeRegular 𝒯 σ`)
if `0 < σ` and `h_T / ρ_T ≤ σ` for every `T` (with `0 < inradius`, so the quotient is
meaningful); on such a family, with a constant `Cref = C(S_hat)` (`∀ S_hat` before `∃ Cref`),
`‖B_T‖₂ ‖B_T⁻¹‖₂ ≤ Cref σ`. `Simplex` (affinely independent vertices) encodes nondegeneracy.

Sources: P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002,
Chapter 3, Theorems 3.1.2 and 3.1.3, pp. 117–120, https://doi.org/10.1137/1.9780898719208;
S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
Springer, 2008, Chapter 4, Section 4.4, pp. 105–110,
https://doi.org/10.1007/978-0-387-75934-0. -/
theorem_wanted shape_regular_affine_scaling {d : ℕ} [NeZero d] :
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S_hat : Simplex ℝ (E d) d) (h_hat_pos : 0 < S_hat.inradius)
        (p : ℝ≥0∞) (hp : (1 : ℝ≥0∞) ≤ p)
        (S : Simplex ℝ (E d) d) (hS : 0 < S.inradius)
        (e : (E d) ≃L[ℝ] (E d)) (b : E d)
        (hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S))
        (v : E d → ℝ) (hv : MemSobolevOn m p (simplexSet S) v),
        MemSobolevOn m p (simplexSet S_hat) (fun x => v (e x + b))
        ∧ sobolevSeminorm m p (simplexSet S) v ≤
          (ENNReal.ofReal C) * ((ENNReal.ofReal ‖e.symm.toContinuousLinearMap‖) ^ m) *
          ((ENNReal.ofReal |LinearMap.det (e.toLinearEquiv.toLinearMap)|) ^
            ((p.toReal)⁻¹ : ℝ)) *
          sobolevSeminorm m p (simplexSet S_hat) (fun x => v (e x + b))
        ∧ sobolevSeminorm m p (simplexSet S_hat) (fun x => v (e x + b)) ≤
          (ENNReal.ofReal C) * ((ENNReal.ofReal ‖e.toContinuousLinearMap‖) ^ m) *
          ((ENNReal.ofReal |LinearMap.det (e.toLinearEquiv.toLinearMap)|) ^
            (-((p.toReal)⁻¹) : ℝ)) *
          sobolevSeminorm m p (simplexSet S) v)
    ∧ (∀ (S_hat : Simplex ℝ (E d) d) (h_hat_pos : 0 < S_hat.inradius)
        (S : Simplex ℝ (E d) d) (hS : 0 < S.inradius)
        (e : (E d) ≃L[ℝ] (E d)) (b : E d)
        (hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S)),
        ‖e.toContinuousLinearMap‖ ≤
          Metric.diam (simplexSet S) / (2 * S_hat.inradius)
        ∧ ‖e.symm.toContinuousLinearMap‖ ≤
          Metric.diam (simplexSet S_hat) / (2 * S.inradius))
    ∧ (∀ (S_hat : Simplex ℝ (E d) d) (_h_hat_pos : 0 < S_hat.inradius),
        ∃ Cref : ℝ, 0 ≤ Cref ∧
        ∀ (𝒯 : Set (Set (Simplex ℝ (E d) d))) (σ : ℝ)
          (hreg : IsShapeRegular 𝒯 σ)
          (𝒯_h : Set (Simplex ℝ (E d) d)) (hmem : 𝒯_h ∈ 𝒯)
          (S : Simplex ℝ (E d) d) (hS : S ∈ 𝒯_h)
          (e : (E d) ≃L[ℝ] (E d)) (b : E d)
          (hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S)),
          ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ Cref * σ)

end MathlibExt.Analysis.ShapeRegularAffineScalingWanted
