/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# The determinant of the coordinate Jacobian

The square matrix of coordinate partial derivatives gives the signed Jacobian. Under a local
left inverse its determinant is reciprocal; in the substitution formula its absolute value
weights the volume element.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace MetaMathlibExt

variable {n : ℕ} {x : Fin n → ℝ} {f g : (Fin n → ℝ) → Fin n → ℝ}

/-- **Coordinate and intrinsic Jacobian determinants.** If $f:\mathbb R^n\to\mathbb R^n$ is
Fréchet differentiable at $x$, the determinant of its matrix of partial derivatives at $x$ is the
determinant of the linear map $Df(x)$. This includes $n=0$, with the empty determinant equal
to one.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Proposition
8.3.9, p. 39, and Definition 8.3.10, p. 42. The zero-dimensional convention is included here. -/
theorem det_jacobianMatrix_eq_det_fderiv (hf : DifferentiableAt ℝ f x) :
    (jacobianMatrix f x).det = (fderiv ℝ f x).det := by
  rw [jacobianMatrix_eq_toMatrix'_fderiv _ _ hf, LinearMap.det_toMatrix']

/-- **Chain rule for Jacobian determinants.** Suppose $f,g:\mathbb R^n\to\mathbb R^n$ are
differentiable at $x$ and $f(x)$ respectively, and let $J_h$ denote the determinant of the
matrix of coordinate partial derivatives of $h$. Then $J_{g\circ f}(x)=J_g(f(x))J_f(x)$.
For $n=0$ each empty determinant is one.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3.4, the chain
rule following Definition 8.3.10, p. 42. The zero-dimensional case is included here. -/
theorem det_jacobianMatrix_comp (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    (jacobianMatrix (g ∘ f) x).det = (jacobianMatrix g (f x)).det * (jacobianMatrix f x).det := by
  rw [jacobianMatrix_comp f g x hf hg, Matrix.det_mul]

/-- **Jacobian determinant of a local left inverse.** Suppose $f,g:\mathbb R^n\to\mathbb R^n$
are differentiable at $x$ and $f(x)$ respectively and $g(f(t))=t$ on a neighbourhood of $x$.
Writing $J$ for the determinant of the coordinate partial derivative matrix, $J_f(x)\ne0$ and
$J_g(f(x))=1/J_f(x)$. This includes $n=0$ with empty determinant one.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3.4, p. 42, and
§8.5, Theorem 8.5.1, p. 51. The source gives the inverse derivative for a local $C^1$ inverse;
the reciprocal determinant for a differentiable left inverse is derived here. -/
theorem det_jacobianMatrix_of_localLeftInverse (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (hgf : g ∘ f =ᶠ[𝓝 x] id) :
    (jacobianMatrix f x).det ≠ 0 ∧ (jacobianMatrix g (f x)).det = (jacobianMatrix f x).det⁻¹ := by
  have H : (jacobianMatrix g (f x)).det * (jacobianMatrix f x).det = 1 := by
    rw [← det_jacobianMatrix_comp hf hg, det_jacobianMatrix_eq_det_fderiv (hg.comp x hf),
      hgf.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  have hn : (jacobianMatrix f x).det ≠ 0 := by
    intro hz
    simp [hz] at H
  refine ⟨hn, ?_⟩
  rw [← one_div, eq_div_iff hn, H]

/-- **Substitution using the matrix of partial derivatives.** Let $S$ be a Borel subset of
$\mathbb R^n$, and let $f:\mathbb R^n\to\mathbb R^n$ be injective on $S$ and differentiable at
each point of $S$. For any real function $h$, integration over $f(S)$ with respect to Lebesgue
measure gives $\int_{f(S)}h=\int_S |J_f(x)|h(f(x))\,dx$, where $J_f(x)$ is the determinant
of the coordinate partial derivative matrix. An integral of a nonintegrable function is zero by
convention; the empty determinant for $n=0$ is one.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.7, Theorem
10.7.2, p. 134, and §8.3, Definition 8.3.10, p. 42. The source uses Riemann integration,
a compact Jordan measurable set, and an injective $C^1$ map with nonzero determinant there;
the Borel-set Lebesgue formulation with the coordinate determinant is derived here. -/
theorem integral_image_eq_integral_abs_det_jacobianMatrix {s : Set (Fin n → ℝ)}
    (hs : MeasurableSet s) (hinj : InjOn f s) (hf : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (h : (Fin n → ℝ) → ℝ) :
    (∫ y in f '' s, h y) = ∫ x in s, |(jacobianMatrix f x).det| * h (f x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx => (hf x hx).hasFDerivAt.hasFDerivWithinAt) hinj]
  apply setIntegral_congr_fun hs
  intro x hx
  dsimp only
  rw [det_jacobianMatrix_eq_det_fderiv (hf x hx), smul_eq_mul]

end MetaMathlibExt
