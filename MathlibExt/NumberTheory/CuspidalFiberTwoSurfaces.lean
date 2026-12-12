/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.WeierstrassSingularPoints
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# Two complex elliptic surfaces with the same cuspidal fiber

## References

* J. S. Milne, *Elliptic Curves*, second edition, II Example 7.1(a,b).
-/

namespace MvPolynomial
open WeierstrassCurve

/-- **Two cuspidal fibers with different surface tangent spaces.**
In the families $y^2=x^3-t$ and $y^2=x^3-t^2$ over $\mathbb C$, putting $t=0$ gives the
same cuspidal Weierstrass cubic. At the origin of the first total surface the differential
of $x^3-t-y^2$ is $-dt$, so the tangent plane is $t=0$. In the second family the entire
Jacobian row at the origin vanishes; the surface is singular there.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), 2021, Chapter II, Example 7.1(a,b), pp. 77–78, states the common cusp, the first surface's tangent plane, and the singularity of the second surface. The Jacobian rows are computed here. -/
public theorem cuspidal_fiber_smooth_and_singular_surfaces :
    let F : MvPolynomial (Fin 3) ℂ := X 0 ^ 3 - X 2 - X 1 ^ 2
    let G : MvPolynomial (Fin 3) ℂ := X 0 ^ 3 - X 2 ^ 2 - X 1 ^ 2
    let J := fun (H : MvPolynomial (Fin 3) ℂ) (i : Fin 3) => eval (0 : Fin 3 → ℂ) (pderiv i H)
    (∀ x y : ℂ, eval ![x,y,0] F = x ^ 3 - y ^ 2 ∧ eval ![x,y,0] G = x ^ 3 - y ^ 2) ∧
      (⟨0,0,0,0,0⟩ : WeierstrassCurve ℂ).IsCusp 0 0 ∧ J F = ![0,0,-1] ∧ J G = 0 ∧
      ∀ v : Fin 3 → ℂ, (∑ i, J F i * v i) = 0 ↔ v 2 = 0 := by
  intro F G J
  have hF : J F = ![0,0,-1] := by
    funext i; fin_cases i <;> norm_num [F,J,pderiv_pow,pderiv_X]
  have hG : J G = 0 := by
    funext i; fin_cases i <;> norm_num [G,J,pderiv_pow,pderiv_X]
  refine ⟨fun x y => by simp [F,G],?_,hF,hG,?_⟩
  · apply isCusp_of_singular
    · norm_num [Affine.equation_iff]
    · simp [Affine.nonsingular_iff']
    · norm_num [c₄,b₂,b₄]
  · intro v; rw [hF]; simp [Fin.sum_univ_succ]

end MvPolynomial
