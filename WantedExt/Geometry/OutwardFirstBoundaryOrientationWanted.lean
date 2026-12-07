/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Orientation

@[expose] public section

namespace MathlibExt.Geometry.OutwardFirstBoundaryOrientationWanted

open scoped Manifold ContDiff Topology

open IsManifold

/-- An orientation field is smooth when, in a smooth local frame near each point, it is
one fixed sign of the frame's orientation. The sign is retained also in dimension zero. -/
def IsSmoothOrientation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (d : ℕ) (o : (p : M) → Orientation ℝ (TangentSpace I p) (Fin d)) : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
    ∃ s : Fin d → (q : M) → TangentSpace I q,
    ∃ hs : IsLocalFrameOn I E ∞ s U,
    ∃ positive : Bool, ∀ (q : M) (hq : q ∈ U),
      o q = if positive then (hs.toBasisAt hq).orientation
        else -(hs.toBasisAt hq).orientation

/-- The sign of an ordered basis relative to an orientation, including an empty basis. -/
noncomputable def basisSign
    {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) (o : Orientation ℝ V (Fin d)) : ℤ := by
  classical
  exact if b.orientation = o then 1 else -1

/-- The differential of the inward coordinate `t ≥ 0` in a half-space chart.
Mathlib's constrained coordinate is the first coordinate. -/
noncomputable def inwardDifferential
    {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
    (c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1))) (p : M) :
    TangentSpace (𝓡∂ (k + 1)) p →L[ℝ] ℝ :=
  mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ)
    (fun q : M => (c q).val 0) p

/-- Outward transversality of a tangent vector `v` at a boundary point `p`: `dt(v) < 0`, where `t`
is the first, nonnegative coordinate of the preferred inward half-space chart at `p`. -/
noncomputable def IsOutward
    {k : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M]
    (p : (𝓡∂ (k + 1)).boundary M) (v : TangentSpace (𝓡∂ (k + 1)) p.val) : Prop :=
  inwardDifferential (chartAt (EuclideanHalfSpace (k + 1)) p.val) p.val v < 0

/-- **Outward-first orientation of a smooth boundary.** An oriented smooth real manifold of
positive dimension has a unique smooth boundary orientation: the sign of an ordered boundary
basis is the ambient sign after prepending any outward transverse vector. Outward means
`dt(v) < 0` in every inward half-space chart, so neither the chart nor the outward vector is
chosen in the prescription. No Riemannian metric is required.

The dimension is written `k + 1`. When `k = 0`, the boundary basis is empty and `Fin.cons`
contains only the outward vector; `basisSign` still distinguishes the two signs of the point.
The manifold uses the standard Hausdorff and second-countable convention.
The smooth boundary structure is supplied explicitly, with smooth inclusion whose differential
identifies its tangent space with `ker dt`. This is the usual meaning of smooth boundary,
expressed explicitly because the boundary set alone does not supply a manifold structure.

Sources: R. Sjamaar, *Manifolds and Differential Forms*, revised 2017, §9.1 and Example 9.6;
L. Sadun, *Notes on Differential Forms*, chapter 2, §1, p. 13 (arXiv:1604.07862v1);
Tau Ceti differential-geometry roadmap, §5.1, outward-first convention. -/
theorem_wanted outward_first_boundary_orientation
    (k : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace (k + 1)) M] [IsManifold (𝓡∂ (k + 1)) ∞ M]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) ((𝓡∂ (k + 1)).boundary M)]
    [IsManifold (𝓡 k) ∞ ((𝓡∂ (k + 1)).boundary M)]
    (o : (p : M) → Orientation ℝ (TangentSpace (𝓡∂ (k + 1)) p) (Fin (k + 1)))
    (h_orientation : IsSmoothOrientation (𝓡∂ (k + 1)) M (k + 1) o)
    (h_inclusion : ContMDiff (𝓡 k) (𝓡∂ (k + 1)) ∞
      (Subtype.val : ((𝓡∂ (k + 1)).boundary M) → M))
    (h_tangent : ∀ p : ((𝓡∂ (k + 1)).boundary M),
      Function.Injective (mfderiv (𝓡 k) (𝓡∂ (k + 1)) Subtype.val p) ∧
      ∀ c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1)),
        c ∈ maximalAtlas (𝓡∂ (k + 1)) ∞ M → p.val ∈ c.source →
        LinearMap.range (mfderiv (𝓡 k) (𝓡∂ (k + 1)) Subtype.val p).toLinearMap =
          LinearMap.ker (inwardDifferential c p.val).toLinearMap) :
    (∀ (p : ((𝓡∂ (k + 1)).boundary M))
        (v : TangentSpace (𝓡∂ (k + 1)) p.val)
        (c : OpenPartialHomeomorph M (EuclideanHalfSpace (k + 1))),
      c ∈ maximalAtlas (𝓡∂ (k + 1)) ∞ M → p.val ∈ c.source →
      (IsOutward p v ↔ inwardDifferential c p.val v < 0)) ∧
    ∃! ob : (p : ((𝓡∂ (k + 1)).boundary M)) →
        Orientation ℝ (TangentSpace (𝓡 k) p) (Fin k),
      IsSmoothOrientation (𝓡 k) ((𝓡∂ (k + 1)).boundary M) k ob ∧
      ∀ (p : ((𝓡∂ (k + 1)).boundary M))
        (w : Module.Basis (Fin k) ℝ (TangentSpace (𝓡 k) p))
        (v : TangentSpace (𝓡∂ (k + 1)) p.val), IsOutward p v →
        ∃ b : Module.Basis (Fin (k + 1)) ℝ (TangentSpace (𝓡∂ (k + 1)) p.val),
          (fun i => b i) = Fin.cons v
            (fun i => mfderiv (𝓡 k) (𝓡∂ (k + 1)) Subtype.val p (w i)) ∧
          basisSign w (ob p) = basisSign b (o p.val)

end MathlibExt.Geometry.OutwardFirstBoundaryOrientationWanted
