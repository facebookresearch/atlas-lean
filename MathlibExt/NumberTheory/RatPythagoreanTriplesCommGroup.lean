/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PythagoreanTripleGroups
public import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Amato's group on rational Pythagorean triples

Rational triples $(x,y,z)$ with $x \ne 0$ and $x^2+y^2=z^2$ form an infinite commutative
group under Amato's product. The product is componentwise multiplication in the coordinates
$(x,z-y,z+y)$, and $(1/x,-y/x^2,z/x^2)$ is the inverse of $(x,y,z)$.

## References

* Roberto Amato, *Groups and Monoid in the Set of Pythagorean Triples*, INTEGERS 24 (2024),
  A5, pp. 1–13, Lemma 1 and formula (4) (p. 3), Theorem 3 (p. 4; proof pp. 4–6).
  https://math.colgate.edu/~integers/y5/y5.pdf
* Roberto Amato, *Some relations among Pythagorean triples*, International Journal of Mathematics
  and Computer Science 16 (2021), no. 1, pp. 143–147. The 2024 article credits this work for the
  corresponding product formula on positive integral triples.
* The proofs of associativity, commutativity, and infinitude in `ratPythagoreanTriples_commGroup`
  adapt the corresponding arguments in `MetaMathlibExt.intPythagoreanTriples_commMonoid`
  (`MathlibExt/NumberTheory/IntPythagoreanTriples.lean`, lines 67–77).
-/

namespace MetaMathlibExt

/-- **Factorized equation for a rational Pythagorean triple.** A rational triple $(x,y,z)$
belongs to $E$ exactly when $x \ne 0$ and $(z-y)(z+y)=x^2$. -/
public theorem mem_ratPythagoreanTriples_iff_mul {v : ℚ × ℚ × ℚ} :
    v ∈ ratPythagoreanTriples ↔
      v.1 ≠ 0 ∧ (v.2.2 - v.2.1) * (v.2.2 + v.2.1) = v.1 ^ 2 := by
  change v.1 ≠ 0 ∧ v.1 ^ 2 + v.2.1 ^ 2 = v.2.2 ^ 2 ↔ _
  constructor <;> rintro ⟨hx, h⟩ <;> refine ⟨hx, ?_⟩ <;> linear_combination -h

/-- **Amato's product in sum and difference coordinates.** Multiply $z+y$ and $z-y$
separately, then recover the new $y$ and $z$ as the half-difference and half-sum. -/
public theorem pythagoreanTripleMul_eq_half_sub_add (u v : ℚ × ℚ × ℚ) :
    pythagoreanTripleMul u v =
      (u.1 * v.1,
        ((u.2.2 + u.2.1) * (v.2.2 + v.2.1) - (u.2.2 - u.2.1) * (v.2.2 - v.2.1)) / 2,
        ((u.2.2 + u.2.1) * (v.2.2 + v.2.1) + (u.2.2 - u.2.1) * (v.2.2 - v.2.1)) / 2) := by
  simp only [pythagoreanTripleMul, Prod.mk.injEq, true_and]
  exact ⟨by ring, by ring⟩

/-- **Group laws for Amato's product on rational Pythagorean triples.** Let $E$ be the set of
rational triples $(x, y, z)$ with $x \ne 0$ and $x^2 + y^2 = z^2$, and let $\star$ be Amato's
product of triples. Then $(1, 0, 1) \in E$; $(u \star v) \star w = u \star (v \star w)$ for all
$u, v, w \in E$; $u \star v = v \star u$ for all $u, v \in E$; $u \star (1, 0, 1) = u$ for every
$u \in E$; every $u \in E$ has some $v \in E$ with $u \star v = (1, 0, 1)$; and $E$ is infinite.

Together with the closure of $E$ under $\star$ (stated separately), this makes $E$ an infinite
commutative group under $\star$ with identity $(1, 0, 1)$.

Source: Roberto Amato, *Groups and Monoid in the Set of Pythagorean Triples*, INTEGERS 24 (2024),
Article A5, Theorem 3 (`integers-2024-A5-thm-3`). -/
public theorem ratPythagoreanTriples_commGroup :
    ((1, 0, 1) : ℚ × ℚ × ℚ) ∈ ratPythagoreanTriples ∧
      (∀ u ∈ ratPythagoreanTriples, ∀ v ∈ ratPythagoreanTriples, ∀ w ∈ ratPythagoreanTriples,
        pythagoreanTripleMul (pythagoreanTripleMul u v) w =
          pythagoreanTripleMul u (pythagoreanTripleMul v w)) ∧
      (∀ u ∈ ratPythagoreanTriples, ∀ v ∈ ratPythagoreanTriples,
        pythagoreanTripleMul u v = pythagoreanTripleMul v u) ∧
      (∀ u ∈ ratPythagoreanTriples, pythagoreanTripleMul u (1, 0, 1) = u) ∧
      (∀ u ∈ ratPythagoreanTriples, ∃ v ∈ ratPythagoreanTriples,
        pythagoreanTripleMul u v = (1, 0, 1)) ∧
      ratPythagoreanTriples.Infinite := by
  refine ⟨by norm_num [mem_ratPythagoreanTriples_iff_mul], ?_, ?_,
    fun u _ => pythagoreanTripleMul_one u, ?_, ?_⟩
  · intro u _ v _ w _
    simp only [pythagoreanTripleMul_eq_half_sub_add, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · intro u _ v _
    simp only [pythagoreanTripleMul_eq_half_sub_add, Prod.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  · rintro ⟨x, y, z⟩ hu
    obtain ⟨hx, h⟩ := mem_ratPythagoreanTriples_iff_mul.mp hu
    change x ≠ 0 at hx
    change (z - y) * (z + y) = x ^ 2 at h
    refine ⟨(1 / x, -y / x ^ 2, z / x ^ 2), ?_, ?_⟩
    · refine mem_ratPythagoreanTriples_iff_mul.mpr ⟨one_div_ne_zero hx, ?_⟩
      change (z / x ^ 2 - -y / x ^ 2) * (z / x ^ 2 + -y / x ^ 2) = (1 / x) ^ 2
      field_simp
      linear_combination h
    · simp only [pythagoreanTripleMul_eq_half_sub_add, Prod.mk.injEq]
      refine ⟨mul_one_div_cancel hx, ?_, ?_⟩
      · field_simp
        ring
      · field_simp
        linear_combination 2 * h
  · apply Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => ((n : ℚ) + 1, 0, (n : ℚ) + 1))
    · intro m n h
      exact_mod_cast add_right_cancel (congrArg Prod.fst h : (m : ℚ) + 1 = (n : ℚ) + 1)
    · intro n
      refine mem_ratPythagoreanTriples_iff_mul.mpr ⟨by positivity, ?_⟩
      simp [pow_two]

end MetaMathlibExt
