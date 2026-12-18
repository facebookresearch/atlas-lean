/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Artin–Schreier data of the function field of Poonen's curve $X$, for $q$ even

In the proof of Lemma 2.3 of B. Poonen, "Characterizing integers among rational numbers with a
universal-existential formula", Amer. J. Math. 131 (2009), 675–682, for $q$ even the curve $X$ is
defined by $x_1^2 + x_1y_1 + cy_1^2 = 1$, $x_2^2 + x_2y_2 + cy_2^2 = 1$, $y_1 + y_2 = a$, and
"The geometric properties of $X$ are the same as in the odd $q$ case". With $u_1 = x_1/y_1$ and
$u_2 = x_2/y_2$ the function field is $\mathbb{F}_q(y_1)(u_1, u_2)$, where
$u_1^2 + u_1 = c + 1/y_1^2$ and $u_2^2 + u_2 = c + 1/(a + y_1)^2$. That it has degree $4$ over
$\overline{\mathbb{F}}_q(y_1)$ rests on the fact that neither right side nor their sum has the form
$w^2 + w$ in the rational function field. This file proves that fact,
`PoonenCurve.not_exists_sq_add_self_ratFunc_even`, over any field of characteristic $2$ and for
$a \ne 0$; the degree-$4$ consequence (Artin–Schreier theory) is not formalized here.

The argument: multiplying a solution by the denominator gives an element of $K(y)$ that is integral
over $K[y]$, hence a polynomial $p$ with $p^2 + bp = d$; differentiating, in characteristic $2$,
and evaluating at the pole gives a contradiction.
-/

set_option autoImplicit false

@[expose] public section

open Polynomial

namespace PoonenCurve

variable {K : Type*} [Field K]

-- A root in `K(y)` of a monic quadratic over `K[y]` lies in `K[y]`.
private theorem exists_eq_of_sq_add_mul {r : RatFunc K} {b d : K[X]}
    (h : r ^ 2 + algebraMap K[X] (RatFunc K) b * r = algebraMap K[X] (RatFunc K) d) :
    ∃ p : K[X], algebraMap K[X] (RatFunc K) p = r := by
  have hdeg : (C b * X - C d).degree < 2 :=
    (degree_sub_le _ _).trans_lt (max_lt ((degree_C_mul_X_le b).trans_lt (by norm_num))
      (degree_C_le.trans_lt (by norm_num)))
  refine IsIntegrallyClosed.isIntegral_iff.1 ⟨X ^ 2 + (C b * X - C d), monic_X_pow_add hdeg, ?_⟩
  simp [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, ← h]

-- In characteristic `2`: a polynomial `p` with `p ^ 2 + b * p = d` does not exist when, at some
-- `r`, `b` vanishes, `b'` does not, `d'` vanishes and `d` does not.
private theorem false_of_sq_add_mul (h2 : (2 : K) = 0) {p b d : K[X]} {r : K}
    (h : p ^ 2 + b * p = d) (hb : b.eval r = 0) (hb' : (derivative b).eval r ≠ 0)
    (hd' : (derivative d).eval r = 0) (hd : d.eval r ≠ 0) : False := by
  have e := congrArg (fun f => (derivative f).eval r) h
  simp only [derivative_add, derivative_sq, derivative_mul, eval_add, eval_mul, eval_C, hb,
    hd', h2, zero_mul, zero_add, add_zero] at e
  have hp : p.eval r = 0 := (mul_eq_zero.1 e).resolve_left hb'
  apply hd
  rw [← h]
  simp [hp, hb]

/-- Let `K` be a field, let `g, e ∈ K[X]` with `g ≠ 0`, and suppose `w ∈ K(y)` satisfies
`w ^ 2 + w = e / g ^ 2` in `K(y)`. Then there exists a polynomial `p ∈ K[X]` with
`p ^ 2 + g * p = e`. -/
private theorem exists_sq_add_mul_eq_of_sq_add_self {g e : K[X]} (hg : g ≠ 0) {w : RatFunc K}
    (hw : w ^ 2 + w = algebraMap K[X] (RatFunc K) e / (algebraMap K[X] (RatFunc K) g) ^ 2) :
    ∃ p : K[X], p ^ 2 + g * p = e := by
  set φ := algebraMap K[X] (RatFunc K)
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have hg' : φ g ≠ 0 := (map_ne_zero_iff φ hφ).2 hg
  have key : (φ g * w) ^ 2 + φ g * (φ g * w) = φ e := by
    rw [show (φ g * w) ^ 2 + φ g * (φ g * w) = φ g ^ 2 * (w ^ 2 + w) by ring, hw]
    field_simp
  obtain ⟨p, hp⟩ := exists_eq_of_sq_add_mul key
  refine ⟨p, hφ ?_⟩
  rw [map_add, map_mul, map_pow, hp, key]

/-- **The Artin–Schreier data of the function field of $X$ are nontrivial, for $q$ even.** Let $K$
be a field of characteristic $2$ and let $c, a \in K$ with $a \ne 0$. In the rational function
field $K(y)$, none of
$$c + \frac{1}{y^2}, \qquad c + \frac{1}{(a + y)^2},
\qquad \Bigl(c + \frac{1}{y^2}\Bigr) + \Bigl(c + \frac{1}{(a + y)^2}\Bigr)$$
has the form $w^2 + w$ with $w \in K(y)$. These are the conditions under which, by
Artin–Schreier theory, adjoining roots $u_1$, $u_2$ of $u^2 + u = c + 1/y^2$ and
$u^2 + u = c + 1/(a + y)^2$ gives an extension of $K(y)$ of degree $4$ (for
$K = \overline{\mathbb{F}}_q$); this lemma states only the three facts.

The proof: multiplying $w$ by $y$, by $a + y$, or by $y(a + y)$ gives an element integral over
$K[y]$, hence a polynomial $p$ with $p^2 + bp = d$; differentiating, in characteristic $2$, and
evaluating at $y = 0$, resp. $y = a$, gives $p = 0$ there, against $d \ne 0$ there.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"we seek an $\mathbb{F}_q$-point on the curve $X$ defined by $x_1^2 + x_1y_1 + cy_1^2 = 1$,
$x_2^2 + x_2y_2 + cy_2^2 = 1$, $y_1 + y_2 = a$, $y_1, y_2 \ne 0$. The geometric properties of $X$
are the same as in the odd $q$ case." -/
theorem not_exists_sq_add_self_ratFunc_even (hK : ringChar K = 2) (c : K) {a : K} (ha : a ≠ 0) :
    (¬ ∃ w : RatFunc K, w ^ 2 + w = RatFunc.C c + 1 / RatFunc.X ^ 2) ∧
      (¬ ∃ w : RatFunc K, w ^ 2 + w = RatFunc.C c + 1 / (RatFunc.C a + RatFunc.X) ^ 2) ∧
      (¬ ∃ w : RatFunc K, w ^ 2 + w = (RatFunc.C c + 1 / RatFunc.X ^ 2) +
        (RatFunc.C c + 1 / (RatFunc.C a + RatFunc.X) ^ 2)) := by
  have h2 : (2 : K) = 0 := by
    have h := ringChar.Nat.cast_ringChar (R := K)
    rwa [hK, Nat.cast_ofNat] at h
  set φ := algebraMap K[X] (RatFunc K)
  have hX : φ X = RatFunc.X := RatFunc.algebraMap_X
  have hC : ∀ b : K, φ (C b) = RatFunc.C b := RatFunc.algebraMap_C
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] (RatFunc K)
  have h2' : (2 : RatFunc K) = 0 := by
    rw [← map_ofNat RatFunc.C 2, h2, map_zero]
  have hX0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have haX' : (C a + X : K[X]) ≠ 0 := by
    rw [add_comm]
    exact X_add_C_ne_zero a
  have haX : (RatFunc.C a + RatFunc.X : RatFunc K) ≠ 0 := by
    rw [← hC, ← hX, ← map_add]
    exact (map_ne_zero_iff φ hφ).2 haX'
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨p, hp⟩ := exists_sq_add_mul_eq_of_sq_add_self (g := X) (e := C c * X ^ 2 + 1)
      X_ne_zero (by
        rw [hw]
        simp only [map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
          RatFunc.algebraMap_C]
        field_simp)
    exact false_of_sq_add_mul h2 hp (r := 0) (by simp) (by simp) (by simp) (by simp)
  · rintro ⟨w, hw⟩
    obtain ⟨p, hp⟩ := exists_sq_add_mul_eq_of_sq_add_self (g := C a + X)
      (e := C c * (C a + X) ^ 2 + 1) haX' (by
        rw [hw]
        simp only [map_add, map_mul, map_pow, map_one, RatFunc.algebraMap_X,
          RatFunc.algebraMap_C]
        field_simp)
    exact false_of_sq_add_mul h2 hp (r := -a) (by simp) (by simp) (by simp [derivative_sq, h2])
      (by simp)
  · rintro ⟨w, hw⟩
    obtain ⟨p, hp⟩ := exists_sq_add_mul_eq_of_sq_add_self (g := X * (C a + X))
      (e := (C a + X) ^ 2 + X ^ 2) (mul_ne_zero X_ne_zero haX') (by
        rw [hw]
        simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        field_simp
        linear_combination (RatFunc.C c * RatFunc.X ^ 2 * (RatFunc.C a + RatFunc.X) ^ 2) * h2')
    exact false_of_sq_add_mul h2 hp (r := 0) (by simp) (by simpa using ha)
      (by simp [derivative_sq, h2]) (by simpa using ha)

end PoonenCurve
