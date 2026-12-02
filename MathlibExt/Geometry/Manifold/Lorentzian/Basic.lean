/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Lorentzian metrics and spacetimes

A *Lorentzian metric* on a smooth manifold `M` is a smooth field of symmetric bilinear forms
`g_x` on the tangent spaces `T_x M` of index one, signature `(-, +, …, +)`. A *spacetime* is a
Lorentzian manifold with its Levi-Civita connection and a time orientation. References with the
same conventions: B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983);
E. Witten, *Light rays, singularities, and all that*, Rev. Mod. Phys. 92 (2020), §2 (causal paths)
and §5 (arXiv:1901.03928).

## Main definitions

* `Lorentzian.LorentzianMetric I M`: a smooth Lorentzian metric. The signature is stated as:
  at every point some vector `v` has `g(v, v) < 0` and `g` is positive definite on the
  `g`-orthogonal complement of `v`. For a symmetric bilinear form on a finite-dimensional space
  this is equivalent to having index one, since the space is then the `g`-orthogonal direct sum of
  the line through `v` and its complement.
* `Lorentzian.LorentzianMetric.nondegenerate`: such a form is nondegenerate.
* `Lorentzian.Spacetime I M`: a Lorentzian metric with a smooth covariant derivative on `TM` that
  is torsion-free and compatible with the metric, and a smooth timelike vector field fixing the
  time orientation.
* `Lorentzian.Spacetime.IsTimelike`, `IsNull`, `IsCausal` and their future-directed versions
  `IsFutureTimelike`, `IsFutureNull`, `IsFutureCausal`.

## Implementation notes

The connection is part of the data, constrained by the two equations that characterize the
Levi-Civita connection: zero torsion and `X g(Y, Z) = g(∇_X Y, Z) + g(Y, ∇_X Z)`. For a
nondegenerate metric the Koszul formula shows that a torsion-free metric connection is unique on
differentiable vector fields (the fundamental theorem of semi-Riemannian geometry), and it exists
for every smooth metric; neither fact for indefinite metrics is formalized here (Mathlib proves
both for Riemannian metrics only).
Every quantity this library builds from the connection (geodesics, Ricci curvature, null
expansions) uses it only on differentiable vector fields, so it does not depend on the choice.
Requiring smoothness of the connection (`ContMDiffCovariantDerivative`) is harmless for the same
reason and makes the curvature of `MathlibExt.Geometry.Manifold.VectorBundle.CovariantDerivative.
Curvature` the actual curvature tensor.

A time orientation is a choice of one of the two time cones at every point, continuously; it is
given here by a smooth timelike vector field `T`, the future cone at `x` being the cone of `T x`.
Every continuous choice of cones is represented by a smooth timelike vector field (a standard fact
from O'Neill's book, not formalized here), so this loses no generality.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- **Lorentzian metric.** Let $M$ be a smooth manifold modelled on a real normed space $E$. A
smooth Lorentzian metric on $M$ assigns to every point $x \in M$ a continuous bilinear form
$g_x : T_xM \times T_xM \to \mathbb{R}$ such that $g_x$ is symmetric; $g_x$ has signature
$(-, +, \dots, +)$, stated as: some $v \in T_xM$ has $g_x(v, v) < 0$ and every nonzero
$w \in T_xM$ with $g_x(v, w) = 0$ has $g_x(w, w) > 0$; and $x \mapsto g_x$ is a $C^\infty$ section
of the bundle of bilinear forms on $TM$.
Source: O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (index one,
convention $(-, +, \dots, +)$). -/
structure LorentzianMetric [IsManifold I ∞ M] where
  /-- The bilinear form `g x` on the tangent space at `x`. -/
  g (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  /-- Symmetry: `g x v w = g x w v`. -/
  symm (x : M) (v w : TangentSpace I x) : g x v w = g x w v
  /-- Lorentzian signature: some `v` has `g x v v < 0`, and `g x` is positive definite on the
  vectors `g x`-orthogonal to `v`. -/
  exists_timelike_posDef (x : M) : ∃ v : TangentSpace I x, g x v v < 0 ∧
    ∀ w : TangentSpace I x, g x v w = 0 → w ≠ 0 → 0 < g x w w
  /-- Smoothness of `x ↦ g x` as a section of the bundle of bilinear forms on `TM`. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x))

namespace LorentzianMetric

variable {I M} [IsManifold I ∞ M]

/-- **A Lorentzian metric is nondegenerate.** Let $g$ be a Lorentzian metric on $M$ and
$x \in M$. If $u \in T_xM$ satisfies $g_x(u, w) = 0$ for every $w \in T_xM$, then $u = 0$. -/
theorem nondegenerate (G : LorentzianMetric I M) (x : M) (u : TangentSpace I x)
    (hu : ∀ w : TangentSpace I x, G.g x u w = 0) : u = 0 := by
  obtain ⟨v, hv, hpos⟩ := G.exists_timelike_posDef x
  have huv : G.g x v u = 0 := by rw [G.symm]; exact hu v
  by_contra hne
  have := hpos u huv hne
  rw [hu u] at this
  exact lt_irrefl _ this

end LorentzianMetric

/-- **Spacetime.** Let $M$ be a smooth manifold modelled on a finite-dimensional real normed
space $E$. A spacetime structure on $M$ consists of:
* a smooth Lorentzian metric $g$ on $M$ (`LorentzianMetric`);
* a $C^\infty$ covariant derivative $\nabla$ on the tangent bundle $TM$ whose torsion vanishes
  at every point and which is compatible with $g$: for all vector fields $Y, Z$ differentiable at
  $x$ and every $v \in T_xM$, the derivative of $y \mapsto g_y(Y(y), Z(y))$ at $x$ in direction
  $v$ equals $g_x(\nabla_v Y, Z(x)) + g_x(Y(x), \nabla_v Z)$; these two conditions say that
  $\nabla$ is the Levi-Civita connection of $g$;
* a $C^\infty$ vector field $T$ with $g_x(T(x), T(x)) < 0$ at every $x$, a time orientation.

Source: O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (Levi-Civita
connection, time orientation). -/
structure Spacetime [IsManifold I ∞ M] [FiniteDimensional ℝ E] extends LorentzianMetric I M where
  /-- The covariant derivative on `TM`; `connection Y x v` is `∇_v Y` at `x`. -/
  connection : CovariantDerivative I E (TangentSpace I : M → Type _)
  /-- The covariant derivative is `C^∞`. -/
  connection_contMDiff : CovariantDerivative.ContMDiffCovariantDerivative connection ∞
  /-- The covariant derivative is torsion-free. -/
  torsion_eq_zero : ∀ x : M, connection.torsion x = 0
  /-- The covariant derivative is compatible with the metric. -/
  metric_compatible : ∀ (Y Z : Π x : M, TangentSpace I x) (x : M),
    MDiffAt (T% Y) x → MDiffAt (T% Z) x → ∀ v : TangentSpace I x,
      mfderiv I 𝓘(ℝ, ℝ) (fun y ↦ g y (Y y) (Z y)) x v =
        g x (connection Y x v) (Z x) + g x (Y x) (connection Z x v)
  /-- The time orientation: a vector field whose time cone is the future cone. -/
  timeOrientation : Π x : M, TangentSpace I x
  /-- The time orientation is `C^∞`. -/
  timeOrientation_contMDiff : CMDiff ∞ (T% timeOrientation)
  /-- The time orientation is timelike everywhere. -/
  timeOrientation_timelike : ∀ x : M, g x (timeOrientation x) (timeOrientation x) < 0

namespace Spacetime

variable {I M} [IsManifold I ∞ M] [FiniteDimensional ℝ E] (S : Spacetime I M)

/-- A tangent vector `v` at `x` is *timelike* when `g x v v < 0`. -/
def IsTimelike (x : M) (v : TangentSpace I x) : Prop :=
  S.g x v v < 0

/-- A tangent vector `v` at `x` is *null* (lightlike) when `v ≠ 0` and `g x v v = 0`. -/
def IsNull (x : M) (v : TangentSpace I x) : Prop :=
  v ≠ 0 ∧ S.g x v v = 0

/-- A tangent vector `v` at `x` is *causal* when `v ≠ 0` and `g x v v ≤ 0`. -/
def IsCausal (x : M) (v : TangentSpace I x) : Prop :=
  v ≠ 0 ∧ S.g x v v ≤ 0

/-- A *future-directed timelike* vector: timelike and in the time cone of the time orientation,
`g x v (T x) < 0`. -/
def IsFutureTimelike (x : M) (v : TangentSpace I x) : Prop :=
  S.IsTimelike x v ∧ S.g x v (S.timeOrientation x) < 0

/-- A *future-directed null* vector: null and `g x v (T x) < 0` for the time orientation `T`. -/
def IsFutureNull (x : M) (v : TangentSpace I x) : Prop :=
  S.IsNull x v ∧ S.g x v (S.timeOrientation x) < 0

/-- A *future-directed causal* vector: causal and `g x v (T x) < 0` for the time orientation
`T`. -/
def IsFutureCausal (x : M) (v : TangentSpace I x) : Prop :=
  S.IsCausal x v ∧ S.g x v (S.timeOrientation x) < 0

end Spacetime

end Lorentzian
