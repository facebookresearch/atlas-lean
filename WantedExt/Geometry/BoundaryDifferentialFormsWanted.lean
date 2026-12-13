/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public noncomputable section

namespace WantedExt.Geometry.BoundaryDifferentialFormsWanted

open Set
open scoped Manifold ContDiff

/-- A real `k`-form on a manifold `M` modelled on the closed half-space of `ℝⁿ` (`n ≥ 1`),
with no regularity condition: a choice, at each point `p`, boundary points included, of an
alternating `k`-linear map from the full tangent space `T_pM` to `ℝ`. -/
abbrev Form (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (k : ℕ) :=
  (p : M) → TangentSpace (𝓡∂ n) p [⋀^Fin k]→L[ℝ] ℝ

abbrev Chart (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M] :=
  OpenPartialHomeomorph M (EuclideanHalfSpace n)

/-- The chart coordinates of a set `s` of manifold points in a chart `e`: the points `z` of the
target of the extended chart (a relatively open subset of the closed half-space in $\mathbb{R}^n$)
whose image under the inverse extended chart lies in `s`. -/
def chartDomain {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    (e : Chart n M) (s : Set M) : Set (EuclideanSpace ℝ (Fin n)) :=
  (e.extend (𝓡∂ n)).target ∩ (e.extend (𝓡∂ n)).symm ⁻¹' s

/-- The local representative of a `k`-form `α` in a chart `e` at `z ∈ ℝⁿ`: the value of `α`
at the point of `M` with chart coordinates `z`, composed in each argument with the derivative
of the inverse extended chart at `z`, taken within the chart's target in the closed half-space. -/
def chartForm {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} (α : Form n M k)
    (e : Chart n M) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
  (α ((e.extend (𝓡∂ n)).symm z)).compContinuousLinearMap
    (mfderivWithin (𝓡 n) (𝓡∂ n) (e.extend (𝓡∂ n)).symm
      (e.extend (𝓡∂ n)).target z)

/-- Evaluation of `duᵢ₀ ∧ ⋯ ∧ duᵢₖ₋₁`, with determinant normalization. -/
def coordinateWedge {n k : ℕ} (i : Fin k → Fin n)
    (v : Fin k → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Matrix.det (fun r c ↦ v c (i r))

def coefficient {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} (α : Form n M k)
    (e : Chart n M) (i : Fin k ↪o Fin n) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  chartForm α e z (fun r ↦ EuclideanSpace.basisFun (Fin n) ℝ (i r))

/-- A real function `a` on $\mathbb{R}^n$ is locally $C^1$ on a set $D \subseteq \mathbb{R}^n$ when
each point $z \in D$ has an open neighbourhood `U` in $\mathbb{R}^n$ carrying a function that is
$C^1$ on `U` and agrees with `a` on $D \cap U$. -/
def LocalC1 {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ z ∈ D, ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ),
    IsOpen U ∧ z ∈ U ∧ ContDiffOn ℝ 1 f U ∧ EqOn f a (D ∩ U)

def ContinuousInChart {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} (α : Form n M k)
    (e : Chart n M) (s : Set M) : Prop :=
  ∀ i : Fin k ↪o Fin n, ContinuousOn (coefficient α e i) (chartDomain e s)

def C1InChart {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} (α : Form n M k)
    (e : Chart n M) (s : Set M) : Prop :=
  ∀ i : Fin k ↪o Fin n, LocalC1 (chartDomain e s) (coefficient α e i)

def IsContinuousOn {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} (α : Form n M k) (s : Set M) : Prop :=
  ∀ p : M, ContinuousInChart α (chartAt (EuclideanHalfSpace n) p) s

def IsC1On {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} (α : Form n M k) (s : Set M) : Prop :=
  ∀ p : M, C1InChart α (chartAt (EuclideanHalfSpace n) p) s

def localExteriorDerivative {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} (α : Form n M k)
    (e : Chart n M) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  extDerivWithin (chartForm α e) (chartDomain e univ) z

/-- The exterior derivative of a `k`-form `α`, a `(k + 1)`-form, with no regularity of `α`
assumed: at `p`, the exterior derivative, taken within the target of the preferred chart at `p`,
of the local representative of `α` in that chart, evaluated at the chart coordinates of `p` and
composed in each argument with the derivative of that chart at `p`. -/
def exteriorDerivative {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} (α : Form n M k) : Form n M (k + 1) :=
  fun p ↦ (localExteriorDerivative α (chartAt (EuclideanHalfSpace n) p)
    (extChartAt (𝓡∂ n) p p)).compContinuousLinearMap
      (mfderiv (𝓡∂ n) (𝓡 n) (extChartAt (𝓡∂ n) p) p)

/-- The boundary tangent subspace at a point `p` of the manifold `M`: the kernel, in the tangent
space $T_pM$, of the differential at `p` of the normal coordinate (the first coordinate of the
half-space) of the preferred chart at `p`. It is defined at every point of `M`. -/
def boundaryTangent {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] (p : M) :
    Submodule ℝ (TangentSpace (𝓡∂ n) p) :=
  LinearMap.ker ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) 0).comp
    (mfderiv (𝓡∂ n) (𝓡 n) (extChartAt (𝓡∂ n) p) p)).toLinearMap

/-- The trace of a `k`-form `α` at a boundary point `p`: the value of `α` at `p` restricted, in all
`k` arguments, to the boundary tangent subspace at `p`; it is a `k`-form on that subspace. -/
def trace {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] {k : ℕ} (α : Form n M k)
    (p : {p : M // (𝓡∂ n).IsBoundaryPoint p}) :
    boundaryTangent (n := n) p.val [⋀^Fin k]→L[ℝ] ℝ :=
  (α p.val).compContinuousLinearMap (boundaryTangent (n := n) p.val).subtypeL

/-- For a manifold $M$ modelled on the closed half-space of $\mathbb{R}^n$ ($n \geq 1$), the
proposition that the following hold for all $k$-forms $\alpha$, where a smooth chart is one of the
maximal smooth atlas: (1) in every chart and at every point the local representative of $\alpha$ is
$\sum_I a_I\,du_I$ over increasing multi-indices $I$, with $a_I$ its value on the basis vectors
$e_I$; (2) at a boundary point the boundary tangent subspace has dimension $n - 1$ and, in every
smooth chart, consists of the vectors whose image has normal coordinate $0$; (3) a coordinate wedge
whose indices include the normal coordinate vanishes on vectors with normal coordinate $0$. -/
structure BoundaryFormCalculus (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : Prop where
  expansion : ∀ (k : ℕ) (α : Form n M k) (e : Chart n M)
    (z : EuclideanSpace ℝ (Fin n)) (v : Fin k → EuclideanSpace ℝ (Fin n)),
    chartForm α e z v =
      ∑ i : Fin k ↪o Fin n, coefficient α e i z * coordinateWedge i v
  boundary_tangent : ∀ p : M, (𝓡∂ n).IsBoundaryPoint p →
    Module.finrank ℝ (boundaryTangent (n := n) p) = n - 1 ∧
    ∀ (e : Chart n M), e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M → p ∈ e.source →
    ∀ v : TangentSpace (𝓡∂ n) p,
      v ∈ boundaryTangent (n := n) p ↔ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) 0)
        (mfderiv (𝓡∂ n) (𝓡 n) (e.extend (𝓡∂ n)) p v) = 0
  normal_wedge : ∀ (k : ℕ) (i : Fin k ↪o Fin n), (∃ r, i r = 0) →
    ∀ w : Fin k → EuclideanSpace ℝ (Fin n), (∀ r, w r 0 = 0) →
      coordinateWedge i w = 0

/-- For a manifold $M$ modelled on the closed half-space of $\mathbb{R}^n$ ($n \geq 1$), the
proposition that the following hold for all $k$-forms $\alpha$, where a smooth chart is one of the
maximal smooth atlas: (1) for an open $U$ inside the source of a smooth chart $e$, $\alpha$ is
continuous on $U$ if and only if its coefficients in $e$ are continuous on the coordinates of $U$,
and (2) the same for $C^1$; (3) $C^1$ on $U$ implies continuous on $U$; (4) on an open subset of
$\mathbb{R}^n$, being locally the restriction of $C^1$ functions is being $C^1$; (5) at a point $z$
of the target of any chart, two $C^1$ functions on open sets around $z$ that agree with a function
$a$ on the target near $z$ have the same derivative at $z$, equal to the derivative of $a$ within
the target; and for a $C^1$ form $\alpha$: (6) its exterior derivative is continuous; (7) in a
smooth chart its local exterior derivative at $z$ is
$\sum_{I,j} \partial_j a_I(z)\,du_j \wedge du_I$, the derivatives taken within the chart's target;
(8) the local representative of its exterior derivative in a smooth chart is that local exterior
derivative; (9) the local exterior derivatives of two smooth charts agree at every common point once
composed with the charts' derivatives; (10) at points of a smooth chart's target with positive
normal coordinate the local exterior derivative is the ordinary exterior derivative; (11) a
continuous $(k + 1)$-form that agrees with $d\alpha$ at every interior point is $d\alpha$; and
moreover (12) at a boundary point, for vectors with normal coordinate $0$ in a smooth chart, their
images lie in the boundary tangent subspace and the trace of $\alpha$ on them is the local
representative of $\alpha$, equal to $\sum_I a_I\,du_I$ over the $I$ avoiding the normal coordinate.
-/
structure BoundaryFormC1Calculus (n : ℕ) [NeZero n] (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] : Prop where
  continuous_chart : ∀ (k : ℕ) (α : Form n M k) (U : TopologicalSpace.Opens M)
    (e : Chart n M), e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M →
    (U : Set M) ⊆ e.source →
    (IsContinuousOn α U ↔ ContinuousInChart α e U)
  c1_chart : ∀ (k : ℕ) (α : Form n M k) (U : TopologicalSpace.Opens M)
    (e : Chart n M), e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M →
    (U : Set M) ⊆ e.source → (IsC1On α U ↔ C1InChart α e U)
  c1_continuous : ∀ (k : ℕ) (α : Form n M k) (U : TopologicalSpace.Opens M),
    IsC1On α U → IsContinuousOn α U
  interior_c1 : ∀ (D : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ), IsOpen D →
    (LocalC1 D a ↔ ContDiffOn ℝ 1 a D)
  extension_derivative : ∀ (e : Chart n M) (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) (U V : Set (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin n) → ℝ),
    z ∈ chartDomain e univ → IsOpen U → IsOpen V → z ∈ U → z ∈ V →
    ContDiffOn ℝ 1 f U → ContDiffOn ℝ 1 g V →
    EqOn f a (chartDomain e univ ∩ U) → EqOn g a (chartDomain e univ ∩ V) →
    fderiv ℝ f z = fderiv ℝ g z ∧
      fderivWithin ℝ a (chartDomain e univ) z = fderiv ℝ f z
  derivative_continuous : ∀ (k : ℕ) (α : Form n M k),
    IsC1On α univ → IsContinuousOn (exteriorDerivative α) univ
  derivative_coordinate : ∀ (k : ℕ) (α : Form n M k), IsC1On α univ →
    ∀ (e : Chart n M), e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M →
    ∀ z ∈ chartDomain e univ, ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin n),
    localExteriorDerivative α e z v =
      ∑ i : Fin k ↪o Fin n, ∑ j : Fin n,
        fderivWithin ℝ (coefficient α e i) (chartDomain e univ) z
          (EuclideanSpace.basisFun (Fin n) ℝ j) * coordinateWedge (Fin.cons j i) v
  derivative_chart : ∀ (k : ℕ) (α : Form n M k), IsC1On α univ →
    ∀ (e : Chart n M), e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M →
    ∀ z ∈ chartDomain e univ,
      chartForm (exteriorDerivative α) e z = localExteriorDerivative α e z
  derivative_overlap : ∀ (k : ℕ) (α : Form n M k), IsC1On α univ →
    ∀ (e f : Chart n M), e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M →
    f ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M → ∀ p : M, p ∈ e.source → p ∈ f.source →
      (localExteriorDerivative α e (e.extend (𝓡∂ n) p)).compContinuousLinearMap
        (mfderiv (𝓡∂ n) (𝓡 n) (e.extend (𝓡∂ n)) p) =
      (localExteriorDerivative α f (f.extend (𝓡∂ n) p)).compContinuousLinearMap
        (mfderiv (𝓡∂ n) (𝓡 n) (f.extend (𝓡∂ n)) p)
  derivative_interior : ∀ (k : ℕ) (α : Form n M k), IsC1On α univ →
    ∀ (e : Chart n M), e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M →
    ∀ z ∈ chartDomain e univ, 0 < z 0 →
      localExteriorDerivative α e z = extDeriv (chartForm α e) z
  derivative_unique : ∀ (k : ℕ) (α : Form n M k), IsC1On α univ →
    ∀ η : Form n M (k + 1), IsContinuousOn η univ →
    (∀ p : M, (𝓡∂ n).IsInteriorPoint p → η p = exteriorDerivative α p) →
    η = exteriorDerivative α
  trace_coordinates : ∀ (k : ℕ) (α : Form n M k)
    (p : {p : M // (𝓡∂ n).IsBoundaryPoint p}) (e : Chart n M),
    e ∈ IsManifold.maximalAtlas (𝓡∂ n) ∞ M → p.val ∈ e.source →
    ∀ w : Fin k → EuclideanSpace ℝ (Fin n), (∀ r, w r 0 = 0) →
    let z := e.extend (𝓡∂ n) p.val
    let B := mfderivWithin (𝓡 n) (𝓡∂ n) (e.extend (𝓡∂ n)).symm
      (e.extend (𝓡∂ n)).target z
    ∃ h : ∀ r, B (w r) ∈ boundaryTangent (n := n) p.val,
      trace α p (fun r ↦ ⟨B (w r), h r⟩) = chartForm α e z w ∧
      trace α p (fun r ↦ ⟨B (w r), h r⟩) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↪o Fin n ↦ ∀ r, i r ≠ 0),
          coefficient α e i z * coordinateWedge i w

/-- **Forms on a manifold with smooth boundary: coordinate expansion and boundary tangent space.**
On a smooth manifold of dimension $n$ with smooth boundary, in every chart and at every point the
local representative of a $k$-form $\alpha$ is $\sum_I a_I\,du_I$ over increasing multi-indices $I$,
with $a_I$ its value on the basis vectors $e_I$; at a boundary point the tangent space to the
boundary has dimension $n - 1$ and, in every smooth chart, consists of the vectors whose image has
normal coordinate $0$.

Mathlib's half-space has normal coordinate $0$; permuting coordinates gives Sjamaar's
last-coordinate convention. Here the dimension $n$ is positive.

Sources: R. Sjamaar, *Manifolds and Differential Forms*, revised 2017,
https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf: Theorem 7.14, Example 7.15 and
Definition 7.16 (forms as alternating maps on tangent spaces, depending smoothly on the point, and
their coordinate expansion), and §9.1 (the half-space, boundary points and the tangent space to the
boundary). The coordinate expansion is stated here for every form, without the source's smoothness;
the vanishing of a wedge containing the normal differential on boundary vectors is derived here. -/
public theorem_wanted boundaryFormCalculus (n : ℕ) [NeZero n] (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] :
    BoundaryFormCalculus n M

/-- **Calculus of real differential forms up to a smooth boundary.** Real differential forms on a
smooth positive-dimensional manifold with smooth boundary: coefficient continuity is relative, and
$C^1$ means local restriction of ambient $C^1$ functions. These definitions are independent of
smooth boundary coordinates and give the usual interior notions. For a $C^1$ form
$\alpha = \sum_I a_I\,du_I$, the coordinate formula
$d\alpha = \sum_{I,j} (\partial_j a_I)\,du_j \wedge du_I$ is extension-independent, agrees in every
chart, and defines a continuous form, the only continuous form that agrees with it at every interior
point. The trace restricts the alternating functional to the boundary tangent subspace, preserves
degree, and discards wedges containing the normal differential. No differentiable zero extension is
assumed.

Sjamaar treats smooth forms (Definition 7.16; §7.2, before Definition 7.16, p. 99, where the
coefficients $f_I$ are smooth) and the exterior derivative on manifolds without boundary (§7.1);
none of these clauses is in the source. Provenance: Tau Ceti differential-geometry roadmap, §5.1,
revision 8cc2f79f60ebc394160c214a3d0abd16c3c0aff9, DifferentialGeometry/README.md. -/
public theorem_wanted boundaryFormC1Calculus (n : ℕ) [NeZero n] (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] :
    BoundaryFormC1Calculus n M

end WantedExt.Geometry.BoundaryDifferentialFormsWanted
