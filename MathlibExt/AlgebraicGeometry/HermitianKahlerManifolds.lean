/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.KahlerClassGeometry
public import MathlibExt.LinearAlgebra.AlmostComplexStructure
public import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Hermitian and Kähler manifolds

A complex manifold of complex dimension `n` is a charted space on `ℂⁿ = Coordinates n` whose
transition maps are holomorphic (`IsManifold 𝓘(ℂ, Coordinates n) ∞ M`); the same atlas makes it a
smooth real manifold of dimension `2n` (`IsManifold 𝓘(ℝ, Coordinates n) ∞ M`). Every real tangent
space is `Coordinates n` as a real vector space, and multiplication by `i` in the charts is the
complex structure `J` of the manifold (`tangentComplexStructure`); it does not depend on the chart
because the transition maps are holomorphic.

## Main definitions

* `HermitianMetric n M`: a smooth Riemannian metric `g` on the real tangent bundle of `M` with
  `g(J u, J v) = g(u, v)`.
* `HermitianMetric.fundamentalForm`: its fundamental `2`-form `ω(u, v) = g(J u, v)`.
* `HermitianMetric.IsKahler`: the metric is Kähler when `dω = 0`, for the exterior derivative of
  `MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms` (computed in the chart at each point).

## Main results

* `HermitianMetric.fundamentalForm_apply`: `ω(u, v) = g(J u, v)`.
* `HermitianMetric.fundamentalForm_tangentComplexStructure`: `ω(J u, J v) = ω(u, v)`.
* `HermitianMetric.fundamentalForm_apply_self_tangentComplexStructure`: `ω(u, J u) = g(u, u)`.

## References

* C. Voisin, *Hodge Theory and Complex Algebraic Geometry, I*, Cambridge Studies in Advanced
  Mathematics 76, Cambridge University Press, 2002, §3.1.
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, §3.1.
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley Classics Library, 1994,
  Ch. 0, §7.
* A. Moroianu, *Lectures on Kähler Geometry*, arXiv:math/0402223, Definitions 5.1 and 5.3.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HermitianKahlerManifolds

open KahlerClassGeometry ManifoldDifferentialForms
open scoped Manifold ContDiff

/-- **The complex structure on the tangent spaces of a complex manifold.** On `ℂⁿ`, regarded as a
real vector space, the almost complex structure `J v = i v` of multiplication by `i`. On a complex
manifold modelled on `ℂⁿ` it acts on each real tangent space, which is `ℂⁿ` through the chart at
the point. -/
abbrev tangentComplexStructure (n : ℕ) : AlmostComplexStructure (Coordinates n) :=
  AlmostComplexStructure.ofComplexModule (Coordinates n)

variable (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

/-- **Hermitian and Kähler manifolds.** Let `M` be a complex manifold of complex dimension `n`,
given by a holomorphic atlas on `ℂⁿ` (`IsManifold 𝓘(ℂ, Coordinates n) ∞ M`) that is also regarded
as a smooth real atlas (`IsManifold 𝓘(ℝ, Coordinates n) ∞ M`), with complex structure `J` on its
real tangent spaces given by multiplication by `i` in the charts (`tangentComplexStructure`). A
Hermitian metric on `M` is a smooth Riemannian metric `g` on the real tangent bundle of the
underlying `2n`-dimensional real manifold (Mathlib's `Bundle.ContMDiffRiemannianMetric`) such that
`g(J u, J v) = g(u, v)` for all `x : M` and all real tangent vectors `u, v` at `x`. Its
fundamental form is `HermitianMetric.fundamentalForm`, and it is Kähler when that form is closed
(`HermitianMetric.IsKahler`).

Sources: C. Voisin, *Hodge Theory and Complex Algebraic Geometry, I*, §3.1; D. Huybrechts,
*Complex Geometry: An Introduction*, §3.1; P. Griffiths and J. Harris, *Principles of Algebraic
Geometry*, Ch. 0, §7; A. Moroianu, *Lectures on Kähler Geometry*, arXiv:math/0402223,
Definition 5.1. -/
structure HermitianMetric [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] extends
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x) where
  /-- The metric is invariant under the complex structure: `g(J u, J v) = g(u, v)`. -/
  inner_tangentComplexStructure (x : M) (u v : Coordinates n) :
    inner x (tangentComplexStructure n u) (tangentComplexStructure n v) = inner x u v

namespace HermitianMetric

variable {n M} [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]

/-- **Fundamental form of a Hermitian metric.** For a Hermitian metric `g` on a complex manifold
`M` with complex structure `J` (`tangentComplexStructure`), the real `2`-form `ω` with
`ω(u, v) = g(J u, v)` at every point `x : M` and all real tangent vectors `u, v` at `x`
(`fundamentalForm_apply`). It is written here as half the alternation of `(u, v) ↦ g(J u, v)`,
which equals `g(J u, v)` because that bilinear form is antisymmetric. No smoothness is recorded
in the form itself.

Sources: C. Voisin, *Hodge Theory and Complex Algebraic Geometry, I*, §3.1; D. Huybrechts,
*Complex Geometry: An Introduction*, §3.1; A. Moroianu, *Lectures on Kähler Geometry*,
arXiv:math/0402223, Definition 5.1. -/
def fundamentalForm (g : HermitianMetric n M) : RoughForm ℝ (Coordinates n) M ⊤ 2 := fun x ↦
  (1 / 2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coordinates n) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((g.inner x.val).comp
        ((Complex.I • ContinuousLinearMap.id ℂ (Coordinates n)).restrictScalars ℝ)))

/-- **Kähler metrics.** A Hermitian metric `g` on a complex manifold `M` is Kähler when its
fundamental form `ω` (`fundamentalForm`) is closed, `dω = 0`, for the exterior derivative of
`MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms.exteriorDerivative`: at each point, the
alternating derivative of the pullback of `ω` to the chart at that point.

Sources: C. Voisin, *Hodge Theory and Complex Algebraic Geometry, I*, §3.1; D. Huybrechts,
*Complex Geometry: An Introduction*, §3.1; A. Moroianu, *Lectures on Kähler Geometry*,
arXiv:math/0402223, Definition 5.3. -/
def IsKahler (g : HermitianMetric n M) : Prop :=
  exteriorDerivative ℝ (Coordinates n) M g.fundamentalForm = 0

/-- A symmetric bilinear form on `ℂⁿ` invariant under `J` is antisymmetric against `J`:
`B(J v, u) = -B(J u, v)`. -/
private theorem swap_aux (B : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (hs : ∀ a b, B a b = B b a)
    (hJ : ∀ a b, B (tangentComplexStructure n a) (tangentComplexStructure n b) = B a b)
    (u v : Coordinates n) :
    B (tangentComplexStructure n v) u = -B (tangentComplexStructure n u) v := by
  rw [← hJ (tangentComplexStructure n v) u, AlmostComplexStructure.apply_apply, map_neg,
    neg_apply, hs]

/-- The metric is antisymmetric against the complex structure: `g(J v, u) = -g(J u, v)`. -/
theorem inner_tangentComplexStructure_swap (g : HermitianMetric n M) (x : M)
    (u v : Coordinates n) :
    g.inner x (tangentComplexStructure n v) u = -g.inner x (tangentComplexStructure n u) v :=
  swap_aux (g.inner x) (g.symm x) (g.inner_tangentComplexStructure x) u v

/-- Half the alternation of `(u, v) ↦ B(J u, v)`, for a symmetric `J`-invariant bilinear form `B`
on `ℂⁿ`, is `B(J u, v)`. -/
private theorem twoForm_apply_aux (B : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (hs : ∀ a b, B a b = B b a)
    (hJ : ∀ a b, B (tangentComplexStructure n a) (tangentComplexStructure n b) = B a b)
    (u v : Coordinates n) :
    ((1 / 2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Coordinates n) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (B.comp ((Complex.I • ContinuousLinearMap.id ℂ (Coordinates n)).restrictScalars ℝ))))
      ![u, v] = B (tangentComplexStructure n u) v := by
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two]
  have h : B (Complex.I • v) u = -B (Complex.I • u) v := swap_aux B hs hJ u v
  change (1 / 2 : ℝ) • ((-1) ^ (0 : ℕ) • B (Complex.I • u) v +
    (-1) ^ (1 : ℕ) • B (Complex.I • v) u) = B (Complex.I • u) v
  rw [h]
  simp only [pow_zero, pow_one, smul_eq_mul]
  ring

/-- **The fundamental form is `g(J u, v)`.** -/
theorem fundamentalForm_apply (g : HermitianMetric n M) (x : M) (u v : Coordinates n) :
    (fundamentalForm g ⟨x, by trivial⟩) ![u, v] = g.inner x (tangentComplexStructure n u) v :=
  twoForm_apply_aux (g.inner x) (g.symm x) (g.inner_tangentComplexStructure x) u v

/-- **The fundamental form is of type `(1, 1)`:** `ω(J u, J v) = ω(u, v)`. -/
theorem fundamentalForm_tangentComplexStructure (g : HermitianMetric n M) (x : M)
    (u v : Coordinates n) :
    (fundamentalForm g ⟨x, by trivial⟩)
        ![tangentComplexStructure n u, tangentComplexStructure n v] =
      (fundamentalForm g ⟨x, by trivial⟩) ![u, v] := by
  rw [fundamentalForm_apply, fundamentalForm_apply, g.inner_tangentComplexStructure]

/-- **The fundamental form is positive on complex lines:** `ω(u, J u) = g(u, u)`. -/
theorem fundamentalForm_apply_self_tangentComplexStructure (g : HermitianMetric n M) (x : M)
    (u : Coordinates n) :
    (fundamentalForm g ⟨x, by trivial⟩) ![u, tangentComplexStructure n u] = g.inner x u u := by
  rw [fundamentalForm_apply, g.inner_tangentComplexStructure]

end HermitianMetric

end MathlibExt.AlgebraicGeometry.HermitianKahlerManifolds
