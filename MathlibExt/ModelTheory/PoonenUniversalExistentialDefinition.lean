/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Rat.Defs
import MathlibExt.Algebra.Quaternion.IntegralitySetsEquation
import MathlibExt.NumberTheory.Rat.PoonenIntegralitySets

/-!
# Poonen's universal-existential definition of the integers in the rationals

B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula",
Amer. J. Math. 131 (2009), 675–682, Theorem 4.1: `ℤ` is defined in `ℚ` by a formula with two
universal quantifiers followed by seven existential quantifiers in front of one polynomial
equation, `exists_forall_two_exists_seven_poonen`. The formula itself is
`mem_range_intCast_iff_forall_exists_poonen`.

The polynomial is the one in Poonen's proof of Theorem 4.1, in the variables `t`, `a`, `b`,
`x₁, x₂, x₃, x₄, y₂, y₃, y₄`:
$$(a + x_1^2 + x_2^2 + x_3^2 + x_4^2)(b + x_1^2 + x_2^2 + x_3^2 + x_4^2) \cdot B,$$
where $B = 0$ is the equation of `Rat.mem_integralitySet_iff_exists_eq_zero`, which says
$t \in T_{a,b}$. For $a \le 0$ or $b \le 0$ a factor vanishes for suitable $x_i$
(`Rat.exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff`); for $a, b > 0$ both factors are positive,
so the formula says $t \in T_{a,b}$; and $\bigcap_{a, b > 0} T_{a,b} = \mathbb{Z}$ (Poonen's
Lemma 2.7, `Rat.iInter_integralitySet_eq_range_intCast`).
-/

set_option autoImplicit false

public section

namespace MathlibExt.ModelTheory.DefiningIntegersInRationalsWanted

open MvPolynomial

-- Poonen's polynomial: `t` is `inl 0`, `a, b` are `inr (inl 0), inr (inl 1)`, and
-- `x₁, x₂, x₃, x₄, y₂, y₃, y₄` are `inr (inr 0), …, inr (inr 6)`.
private noncomputable def poonenPolynomial : MvPolynomial (Fin 1 ⊕ Fin 2 ⊕ Fin 7) ℤ :=
  let t : MvPolynomial (Fin 1 ⊕ Fin 2 ⊕ Fin 7) ℤ := X (.inl 0)
  let a : MvPolynomial (Fin 1 ⊕ Fin 2 ⊕ Fin 7) ℤ := X (.inr (.inl 0))
  let b : MvPolynomial (Fin 1 ⊕ Fin 2 ⊕ Fin 7) ℤ := X (.inr (.inl 1))
  let x : Fin 7 → MvPolynomial (Fin 1 ⊕ Fin 2 ⊕ Fin 7) ℤ := fun i => X (.inr (.inr i))
  (a + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) * (b + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
    ((x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + a * b * x 3 ^ 2 - 1) ^ 2 +
      ∏ n ∈ Finset.range 2310,
        (((n : MvPolynomial (Fin 1 ⊕ Fin 2 ⊕ Fin 7) ℤ) - t - 2 * x 0) ^ 2 - 4 * a * x 4 ^ 2 -
          4 * b * x 5 ^ 2 + 4 * a * b * x 6 ^ 2 - 4) ^ 2)

-- The value of Poonen's polynomial, computed through `eval₂Hom` without expanding the product.
private theorem eval₂_poonenPolynomial (t : ℚ) (a : Fin 2 → ℚ) (x : Fin 7 → ℚ) :
    eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => t) (Sum.elim a x)) poonenPolynomial =
      (a 0 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
        (a 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) *
        ((x 0 ^ 2 - a 0 * x 1 ^ 2 - a 1 * x 2 ^ 2 + a 0 * a 1 * x 3 ^ 2 - 1) ^ 2 +
          ∏ n ∈ Finset.range 2310,
            (((n : ℚ) - t - 2 * x 0) ^ 2 - 4 * a 0 * x 4 ^ 2 - 4 * a 1 * x 5 ^ 2 +
              4 * a 0 * a 1 * x 6 ^ 2 - 4) ^ 2) := by
  simp only [poonenPolynomial, ← coe_eval₂Hom, map_mul, map_add, map_sub, map_pow, map_prod,
    map_natCast, map_ofNat, map_one, eval₂Hom_X', Sum.elim_inl, Sum.elim_inr]

/-- **Poonen's `∀²∃⁷` definition of `ℤ` in `ℚ`.** There is a polynomial `P` with integer
coefficients in the variables `t, a₁, a₂, x₁, …, x₇` such that a rational number `t` is an
integer if and only if for all rationals `a₁, a₂` there are rationals `x₁, …, x₇` with
`P(t, a₁, a₂, x₁, …, x₇) = 0`.

This is B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), Theorem 4.1: "It is possible to define ℤ in ℚ with a
Π₂⁺-formula with 2 universal quantifiers followed by 7 existential quantifiers." A Π₂⁺-formula
is a block of universal quantifiers, then a block of existential quantifiers, in front of an
atomic formula, which in the language of rings is one polynomial equation; an equation between
two terms is the vanishing of their difference, a polynomial with integer coefficients.

The polynomial and the proof are Poonen's, from his proof of Theorem 4.1, p. 4 of the author's
version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>):
"The resulting formula is $(\forall a, b)(\exists x_1, x_2, x_3, x_4, y_2, y_3, y_4)$
$(a + x_1^2 + x_2^2 + x_3^2 + x_4^2)(b + x_1^2 + x_2^2 + x_3^2 + x_4^2) \cdot
[(x_1^2 - ax_2^2 - bx_3^2 + abx_4^2 - 1)^2 + \prod_{n=0}^{2309} ((n - t - 2x_1)^2 - 4ay_2^2 -
4by_3^2 + 4aby_4^2 - 4)^2] = 0$." The bracket vanishes for some $x_i, y_i$ exactly when
$t \in T_{a,b}$ (`Rat.mem_integralitySet_iff_exists_eq_zero`); a factor $a + \sum x_i^2$ can
vanish exactly when $a \le 0$ (`Rat.exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff`, from the
proof of Theorem 3.1: "removing this factor and the corresponding factor for $b$ is equivalent to
restricting the domain of $a, b$ to $\mathbb{Q}_{>0}$"); and
$\bigcap_{a, b \in \mathbb{Q}_{>0}} T_{a,b} = \mathbb{Z}$ (Lemma 2.7,
`Rat.iInter_integralitySet_eq_range_intCast`). -/
theorem exists_forall_two_exists_seven_poonen :
    ∃ P : MvPolynomial (Fin 1 ⊕ Fin 2 ⊕ Fin 7) ℤ, ∀ t : ℚ,
      t ∈ Set.range ((↑) : ℤ → ℚ) ↔
        ∀ a : Fin 2 → ℚ, ∃ x : Fin 7 → ℚ,
          eval₂ (Int.castRingHom ℚ) (Sum.elim (fun _ => t) (Sum.elim a x)) P = 0 := by
  refine ⟨poonenPolynomial, fun t => ?_⟩
  simp only [eval₂_poonenPolynomial]
  -- the bracket has a zero exactly when `t ∈ T_{a,b}`
  have hT : ∀ a b : ℚ, (∃ x : Fin 7 → ℚ,
      (x 0 ^ 2 - a * x 1 ^ 2 - b * x 2 ^ 2 + a * b * x 3 ^ 2 - 1) ^ 2 +
        ∏ n ∈ Finset.range 2310,
          (((n : ℚ) - t - 2 * x 0) ^ 2 - 4 * a * x 4 ^ 2 - 4 * b * x 5 ^ 2 +
            4 * a * b * x 6 ^ 2 - 4) ^ 2 = 0) ↔ t ∈ Rat.integralitySet a b := by
    intro a b
    rw [Rat.mem_integralitySet_iff_exists_eq_zero]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, hx⟩
    · rintro ⟨x₁, x₂, x₃, x₄, y₂, y₃, y₄, h⟩
      exact ⟨![x₁, x₂, x₃, x₄, y₂, y₃, y₄], h⟩
  rw [← Rat.iInter_integralitySet_eq_range_intCast]
  simp only [Set.mem_iInter]
  constructor
  · intro h a
    by_cases ha : a 0 ≤ 0
    · obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := (Rat.exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff _).2 ha
      exact ⟨![x₁, x₂, x₃, x₄, 0, 0, 0], by
        rw [mul_assoc, mul_eq_zero]
        exact Or.inl hx⟩
    by_cases hb : a 1 ≤ 0
    · obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := (Rat.exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff _).2 hb
      exact ⟨![x₁, x₂, x₃, x₄, 0, 0, 0], by
        rw [mul_eq_zero, mul_eq_zero]
        exact Or.inl (Or.inr hx)⟩
    obtain ⟨x, hx⟩ := (hT (a 0) (a 1)).2 (h _ (not_le.1 ha) _ (not_le.1 hb))
    exact ⟨x, by rw [hx, mul_zero]⟩
  · intro h a ha b hb
    obtain ⟨x, hx⟩ := h ![a, b]
    have h1 : 0 < a + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by positivity
    have h2 : 0 < b + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by positivity
    refine (hT a b).1 ⟨x, ?_⟩
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_eq_zero, h1.ne', h2.ne',
      false_or] using hx

/-- **Poonen's explicit `∀²∃⁷` formula for `ℤ` in `ℚ`.** A rational number `t` is an integer if
and only if for all rationals `a, b` there are rationals `x₁, x₂, x₃, x₄, y₂, y₃, y₄` with
`(a + x₁² + x₂² + x₃² + x₄²)(b + x₁² + x₂² + x₃² + x₄²) ·
((x₁² - a x₂² - b x₃² + a b x₄² - 1)² + ∏_{n=0}^{2309} ((n - t - 2x₁)² - 4a y₂² - 4b y₃² +
4ab y₄² - 4)²) = 0`.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, Theorem 4.1 and its proof, p. 4 of the author's
version corrected April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>). -/
theorem mem_range_intCast_iff_forall_exists_poonen (t : ℚ) :
    t ∈ Set.range ((↑) : ℤ → ℚ) ↔
      ∀ a b : ℚ, ∃ x₁ x₂ x₃ x₄ y₂ y₃ y₄ : ℚ,
        (a + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) *
          (b + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) *
          ((x₁ ^ 2 - a * x₂ ^ 2 - b * x₃ ^ 2 + a * b * x₄ ^ 2 - 1) ^ 2 +
            ∏ n ∈ Finset.range 2310,
              (((n : ℚ) - t - 2 * x₁) ^ 2 - 4 * a * y₂ ^ 2 - 4 * b * y₃ ^ 2 +
                4 * a * b * y₄ ^ 2 - 4) ^ 2) = 0 := by
  rw [← Rat.iInter_integralitySet_eq_range_intCast]
  simp only [Set.mem_iInter]
  constructor
  · intro h a b
    by_cases ha : a ≤ 0
    · obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := (Rat.exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff _).2 ha
      exact ⟨x₁, x₂, x₃, x₄, 0, 0, 0, by
        rw [mul_assoc, mul_eq_zero]
        exact Or.inl hx⟩
    by_cases hb : b ≤ 0
    · obtain ⟨x₁, x₂, x₃, x₄, hx⟩ := (Rat.exists_add_sq_add_sq_add_sq_add_sq_eq_zero_iff _).2 hb
      exact ⟨x₁, x₂, x₃, x₄, 0, 0, 0, by
        rw [mul_eq_zero, mul_eq_zero]
        exact Or.inl (Or.inr hx)⟩
    obtain ⟨x₁, x₂, x₃, x₄, y₂, y₃, y₄, hx⟩ :=
      (Rat.mem_integralitySet_iff_exists_eq_zero a b t).1 (h a (not_le.1 ha) b (not_le.1 hb))
    exact ⟨x₁, x₂, x₃, x₄, y₂, y₃, y₄, by rw [hx, mul_zero]⟩
  · intro h a ha b hb
    obtain ⟨x₁, x₂, x₃, x₄, y₂, y₃, y₄, hx⟩ := h a b
    have h1 : 0 < a + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 := by positivity
    have h2 : 0 < b + x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 := by positivity
    refine (Rat.mem_integralitySet_iff_exists_eq_zero a b t).2 ⟨x₁, x₂, x₃, x₄, y₂, y₃, y₄, ?_⟩
    simpa only [mul_eq_zero, h1.ne', h2.ne', false_or] using hx

end MathlibExt.ModelTheory.DefiningIntegersInRationalsWanted
