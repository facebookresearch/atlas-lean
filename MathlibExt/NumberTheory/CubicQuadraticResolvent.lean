/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The quadratic resolvent of a split monic cubic

The two cyclic root expressions are permuted by reordering the roots. Their sum and
product are polynomials in the coefficients, so their quadratic descends to the base field.
Its discriminant agrees with that of the original cubic even in characteristic two.

## References

* K. Conrad, *Galois groups of cubics and quartics in all characteristics*, Theorem 2.1,
  pp. 3–4, <https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquarticallchar.pdf>.
-/

namespace Polynomial

/-- **Quadratic resolvent of a monic cubic.**
For coefficients $a,b,c$ in a field $K$, the quadratic resolvent of $X^3+aX^2+bX+c$
is $X^2+(ab-3c)X+a^3c+b^3+9c^2-6abc$.

Source: K. Conrad, *Galois groups of cubics and quartics in all characteristics*, Theorem 2.1
and Definition 2.2, pp. 3–4,
<https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquarticallchar.pdf>. -/
@[expose] public noncomputable def cubicQuadraticResolvent {K : Type*} [Field K] (a b c : K) :
    K[X] := X^2 + C (a*b - 3*c)*X + C (a^3*c + b^3 + 9*c^2 - 6*a*b*c)

/-- **Cyclic roots and discriminant of the quadratic resolvent of a cubic.**
Let $a,b,c$ be elements of a field $K$, put $f=X^3+aX^2+bX+c$, and let $r,s,t$ be its three
roots counted with multiplicity in an extension field $L$. The two roots of its quadratic
resolvent, counted with multiplicity, are $r^2s+s^2t+t^2r$ and $s^2r+t^2s+r^2t$.
The discriminant of the resolvent equals that of $f$ in $K$, in every characteristic.

Source: K. Conrad, *Galois groups of cubics and quartics in all characteristics*, Theorem 2.1,
pp. 3–4, <https://kconrad.math.uconn.edu/blurbs/galoistheory/cubicquarticallchar.pdf>. -/
public theorem cubic_quadratic_resolvent_factor_discr {K L : Type*} [Field K] [Field L]
    [Algebra K L] (a b c : K) (r s t : L) :
    let f := X^3 + C a*X^2 + C b*X + C c
    let R := cubicQuadraticResolvent a b c
    f.map (algebraMap K L) = (X-C r)*(X-C s)*(X-C t) →
    R.map (algebraMap K L) = (X-C (r^2*s+s^2*t+t^2*r)) * (X-C (s^2*r+t^2*s+r^2*t)) ∧
      R.discr = f.discr := by
  intro f R h
  let φ := algebraMap K L
  have hpol : X^3 + C (φ a)*X^2 + C (φ b)*X + C (φ c) = (X-C r)*(X-C s)*(X-C t) := by
    simpa only [f, φ, Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X] using h
  have hex : (X-C r)*(X-C s)*(X-C t) = X^3 + C (-(r+s+t))*X^2 + C (r*s+r*t+s*t)*X + C (-r*s*t) := by
    simp only [map_neg,map_add,map_mul]; ring
  rw [hex] at hpol
  have v (k : ℕ) := congrArg (fun p : L[X] ↦ p.coeff k) hpol
  have coeffs (u v w : L) (i : ℕ) :
      (X^3 + C u*X^2 + C v*X + C w).coeff i =
      (X^3 : L[X]).coeff i + u*(X^2 : L[X]).coeff i + v*(X : L[X]).coeff i + (C w).coeff i := by
    rw [coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
  have ha : φ a = -(r+s+t) := by
    have h := v 2; rw [coeffs,coeffs] at h; simpa [coeff_X_pow,coeff_X] using h
  have hb : φ b = r*s+r*t+s*t := by
    have h := v 1; rw [coeffs,coeffs] at h; simpa [coeff_X_pow,coeff_X] using h
  have hc : φ c = -r*s*t := by
    have h := v 0; rw [coeffs,coeffs] at h; simpa [coeff_X_pow,coeff_X] using h
  constructor
  · dsimp only [R,cubicQuadraticResolvent]; simp only [Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow,map_C,map_X]
    simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,show algebraMap K L = φ from rfl,ha,hb,hc,
      map_neg]; ring
  · have h₂ : R.degree = 2 := by dsimp [R,cubicQuadraticResolvent]; compute_degree!
    have h₃ : f.degree = 3 := by dsimp [f]; compute_degree!
    rw [discr_of_degree_eq_two h₂, discr_of_degree_eq_three h₃]
    dsimp only [f,R,cubicQuadraticResolvent]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
    norm_num; ring

end Polynomial
