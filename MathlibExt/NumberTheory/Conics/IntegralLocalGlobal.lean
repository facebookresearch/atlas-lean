/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exhibit a conic soluble over every p-adic integer ring but not over the integers

## References

* A. Jorza, Notre Dame Math 40520 (Fall 2018), Homework 2, Problem 6, p. 1,
  <https://academicweb.nd.edu/~ajorza/courses/2018f-m40520/homework/h02.pdf>: posed there as an
  exercise (no integral solutions of $2x^2+7y^2=1$, the rational solution $(1/3,1/3)$, and
  solubility modulo every integer $n \ge 2$ not divisible by $3$); solubility over every
  $\mathbb Z_p$ is proved here.
-/

namespace Rat

private theorem local_of_point {p : ℕ} [Fact p.Prime] {a b c : ℤ} {u v : ℚ}
    (hu : ¬ p ∣ u.den) (hv : ¬ p ∣ v.den) (h : a * u ^ 2 + b * v ^ 2 = c) :
    ∃ x y : ℤ_[p], a*x^2 + b*y^2 = c := by
  refine ⟨⟨u, Padic.norm_rat_le_one hu⟩, ⟨v, Padic.norm_rat_le_one hv⟩, ?_⟩
  apply Subtype.ext
  change (a : ℚ_[p]) * (u : ℚ_[p])^2 + (b : ℚ_[p]) * (v : ℚ_[p])^2 = c
  exact_mod_cast h

/-- **Integral points need not satisfy the local–global principle.** The equation
$2x^2+7y^2=1$ has rational points and points over $\mathbb Z_p$ for every prime $p$, but it has
no integral point.

Source: A. Jorza, Notre Dame Math 40520 (Fall 2018), Homework 2, Problem 6(a,b), p. 1,
<https://academicweb.nd.edu/~ajorza/courses/2018f-m40520/homework/h02.pdf>, posed as an
exercise: it asks to show that the equation has no integral solutions but has the rational
solution $(1/3,1/3)$, and that $2x^2+7y^2 \equiv 1 \pmod n$ has integer solutions for every
integer $n \ge 2$ not divisible by $3$. Non-solubility over $\mathbb Z$, the rational point
and solubility over every $\mathbb Z_p$ (using the point $(3/5,1/5)$ at $p=3$) are proved here. -/
public theorem integral_local_global_counterexample :
    (¬∃ x y : ℤ, 2*x^2 + 7*y^2 = 1) ∧ (∃ x y : ℚ, 2*x^2 + 7*y^2 = 1) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ x y : ℤ_[p], 2*x^2 + 7*y^2 = 1 := by
  refine ⟨?_, ⟨1/3,1/3,by norm_num⟩, ?_⟩
  · rintro ⟨x,y,h⟩
    have hy : y = 0 := by
      by_contra! hn
      have hypos := sq_pos_of_ne_zero hn
      nlinarith [sq_nonneg x]
    rw [hy] at h; omega
  · intro p hp
    have nd (q : ℕ) (hq : q.Prime) (h : p ≠ q) : ¬p ∣ q := fun hd ↦
      h ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp hd)
    by_cases h : p = 3
    · subst p
      simpa using local_of_point (p := 3) (a := 2) (b := 7) (c := 1)
        (u := 3/5) (v := 1/5) (by decide +kernel) (by decide +kernel) (by norm_num)
    · have hu : ¬ p ∣ (1/3 : ℚ).den := by
        rw [show (1/3 : ℚ).den = 3 by decide +kernel]; exact nd 3 Nat.prime_three h
      simpa using local_of_point (p := p) (a := 2) (b := 7) (c := 1)
        (u := 1/3) (v := 1/3) hu hu (by norm_num)

end Rat
