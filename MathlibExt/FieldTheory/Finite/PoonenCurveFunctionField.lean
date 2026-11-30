/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.LinearCombination

/-!
# The radicands of the function field of Poonen's curve $X$, for $q$ odd

In the proof of Lemma 2.3 of B. Poonen, "Characterizing integers among rational numbers with a
universal-existential formula", Amer. J. Math. 131 (2009), 675–682, for $q$ odd the curve $X$ has
the function field $\mathbb{F}_q(x_1)(\sqrt{c(x_1^2 - 1)}, \sqrt{c((a/2 - x_1)^2 - 1)})$, where
$c$ is a nonsquare and $a \ne 0$. That this extension has degree $4$, also over
$\overline{\mathbb{F}}_q(x_1)$, rests on the fact that neither radicand nor their product is a
square in the rational function field. This file proves that fact,
`PoonenCurve.not_isSquare_ratFunc_odd`, over any field of characteristic different from $2$; the
degree-$4$ consequence (Kummer theory) is not formalized here.

The argument: a polynomial that is a square in $K(x)$ is a square in $K[x]$, as $K[x]$ is
integrally closed; and a polynomial with a simple root is not a square.
-/

set_option autoImplicit false

@[expose] public section

open Polynomial

namespace PoonenCurve

variable {K : Type*} [Field K]

-- A polynomial that is a square in `K(x)` is a square in `K[x]`.
private theorem isSquare_of_isSquare_algebraMap {p : K[X]}
    (h : IsSquare (algebraMap K[X] (RatFunc K) p)) : IsSquare p := by
  obtain ⟨r, hr⟩ := h
  have hint : IsIntegral K[X] r := by
    refine ⟨X ^ 2 - C p, ?_, ?_⟩
    · exact monic_X_pow_sub_C p two_ne_zero
    · simp [eval₂_sub, eval₂_C, hr, sq]
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨y, IsFractionRing.injective K[X] (RatFunc K) ?_⟩
  rw [map_mul, hy, hr]

-- A polynomial `q * (X - r)` with `q(r) ≠ 0` is not a square in `K[x]`.
private theorem not_isSquare_mul_X_sub_C {q : K[X]} {r : K} (hq : q.eval r ≠ 0) :
    ¬ IsSquare (q * (X - C r)) := by
  rintro ⟨h, hh⟩
  have hroot : h.IsRoot r := by
    have := congrArg (eval r) hh
    simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero] at this
    exact mul_self_eq_zero.1 this.symm
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 hroot
  have hq' : q = (X - C r) * (g * g) := by
    have hne : (X - C r : K[X]) ≠ 0 := X_sub_C_ne_zero r
    apply mul_right_cancel₀ hne
    rw [hh]
    ring
  apply hq
  rw [hq']
  simp

-- Lifting to `K(x)`.
private theorem not_isSquare_algebraMap_mul_X_sub_C {q : K[X]} {r : K} (hq : q.eval r ≠ 0) :
    ¬ IsSquare (algebraMap K[X] (RatFunc K) (q * (X - C r))) :=
  fun h => not_isSquare_mul_X_sub_C hq (isSquare_of_isSquare_algebraMap h)

/-- **The radicands of the function field of $X$ are not squares, for $q$ odd.** Let $K$ be a
field of characteristic different from $2$ and let $c, a \in K$ with $c \ne 0$ and $a \ne 0$. In
the rational function field $K(x)$, none of
$$c(x^2 - 1), \qquad c\bigl((a/2 - x)^2 - 1\bigr),
\qquad c(x^2 - 1) \cdot c\bigl((a/2 - x)^2 - 1\bigr)$$
is a square. These are the conditions under which, by Kummer theory, adjoining square roots of
the first two gives an extension of $K(x)$ of degree $4$ (for $K = \mathbb{F}_q$ and for
$K = \overline{\mathbb{F}}_q$); this lemma states only the three non-square facts.

The proof: a polynomial that is a square in $K(x)$ is a square in $K[x]$, and each of the three
polynomials has a simple root: $1$, $a/2 - 1$, and $-1$ (or $1$ if $a = -4$).

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version of
June 3, 2008, with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"Eliminating $x_2$ shows that the projective closure $\overline{X}$ of $X$ is a geometrically
integral intersection of two quadrics in $\mathbb{P}^3$, with function field
$\mathbb{F}_q(x_1)(\sqrt{c(1 - x_1^2)}, \sqrt{c(1 - (a/2 - x_1)^2)})$". From
$x_1^2 - cy_1^2 = 1$ the radicands are $c(x_1^2 - 1)$ and $c((a/2 - x_1)^2 - 1)$, as here; the two
forms differ by a square root of $-1$. -/
theorem not_isSquare_ratFunc_odd (hK : ringChar K ≠ 2) {c a : K} (hc : c ≠ 0) (ha : a ≠ 0) :
    ¬ IsSquare (RatFunc.C c * (RatFunc.X ^ 2 - 1) : RatFunc K) ∧
      ¬ IsSquare (RatFunc.C c * ((RatFunc.C (a / 2) - RatFunc.X) ^ 2 - 1) : RatFunc K) ∧
      ¬ IsSquare (RatFunc.C c * (RatFunc.X ^ 2 - 1) *
        (RatFunc.C c * ((RatFunc.C (a / 2) - RatFunc.X) ^ 2 - 1)) : RatFunc K) := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  set φ := algebraMap K[X] (RatFunc K)
  have hX : φ X = RatFunc.X := RatFunc.algebraMap_X
  have hC : ∀ b : K, φ (C b) = RatFunc.C b := RatFunc.algebraMap_C
  refine ⟨?_, ?_, ?_⟩
  · have e : (RatFunc.C c * (RatFunc.X ^ 2 - 1) : RatFunc K) =
        φ ((C c * (X + C 1)) * (X - C 1)) := by
      simp only [map_mul, map_add, map_sub, hX, hC, map_one]
      ring
    rw [e]
    refine not_isSquare_algebraMap_mul_X_sub_C ?_
    simp only [eval_mul, eval_C, eval_add, eval_X]
    exact mul_ne_zero hc (by rw [one_add_one_eq_two]; exact h2)
  · have e : (RatFunc.C c * ((RatFunc.C (a / 2) - RatFunc.X) ^ 2 - 1) : RatFunc K) =
        φ ((C c * (X - C (a / 2 + 1))) * (X - C (a / 2 - 1))) := by
      simp only [map_mul, map_add, map_sub, hX, hC, map_one]
      ring
    rw [e]
    refine not_isSquare_algebraMap_mul_X_sub_C ?_
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    refine mul_ne_zero hc ?_
    rw [show a / 2 - 1 - (a / 2 + 1) = -2 by ring]
    exact neg_ne_zero.2 h2
  · have h8 : (2 : K) * 2 * 2 ≠ 0 := mul_ne_zero (mul_ne_zero h2 h2) h2
    by_cases ha4 : a = -4
    · subst ha4
      have hm : (-4 / 2 : K) = -2 := by rw [div_eq_iff h2]; ring
      have e : (RatFunc.C c * (RatFunc.X ^ 2 - 1) *
          (RatFunc.C c * ((RatFunc.C (-4 / 2) - RatFunc.X) ^ 2 - 1)) : RatFunc K) =
          φ ((C (c * c) * (X + C 1) * ((C (-4 / 2) - X) ^ 2 - 1)) * (X - C 1)) := by
        simp only [map_mul, map_add, map_sub, map_pow, hX, hC, map_one]
        ring
      rw [e]
      refine not_isSquare_algebraMap_mul_X_sub_C ?_
      simp only [eval_mul, eval_C, eval_add, eval_sub, eval_pow, eval_X, eval_one, hm]
      rw [show ((-2 : K) - 1) ^ 2 - 1 = 2 * 2 * 2 by ring, one_add_one_eq_two]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hc) h2) h8
    · have e : (RatFunc.C c * (RatFunc.X ^ 2 - 1) *
          (RatFunc.C c * ((RatFunc.C (a / 2) - RatFunc.X) ^ 2 - 1)) : RatFunc K) =
          φ ((C (c * c) * (X - C 1) * ((C (a / 2) - X) ^ 2 - 1)) * (X - C (-1))) := by
        simp only [map_mul, map_sub, map_pow, map_neg, hX, hC, map_one]
        ring
      rw [e]
      refine not_isSquare_algebraMap_mul_X_sub_C ?_
      simp only [eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
      have ha2 : a / 2 ≠ 0 := div_ne_zero ha h2
      have ha4' : a / 2 + 2 ≠ 0 := fun h => ha4 (by
        have := (div_eq_iff h2).1 (show a / 2 = -2 by linear_combination h)
        linear_combination this)
      rw [show (a / 2 - -1) ^ 2 - 1 = a / 2 * (a / 2 + 2) by ring,
        show (-1 - 1 : K) = -2 by ring]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hc) (neg_ne_zero.2 h2))
        (mul_ne_zero ha2 ha4')

end PoonenCurve
