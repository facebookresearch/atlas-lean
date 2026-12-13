/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib

/-! # The singular reductions of a genus-two equation -/

namespace MetaMathlibExt
open Finset
private def F {K : Type*} [Field K] (x y : K) :=
  y ^ 2 + (-7 * x ^ 2 + 6 * x - 1) * y + x ^ 5

private def dx {K : Type*} [Field K] (x y : K) :=
  (-14 * x + 6) * y + 5 * x ^ 4

private def dy {K : Type*} [Field K] (x y : K) :=
  2 * y - 7 * x ^ 2 + 6 * x - 1

private def sing {K : Type*} [Field K] (x y : K) :=
  F x y = 0 ∧ dx x y = 0 ∧ dy x y = 0

private def H {K : Type*} [Field K] (x : K) :=
  (-7 * x ^ 2 + 6 * x - 1) ^ 2 - 4 * x ^ 5

private def dH {K : Type*} [Field K] (x : K) :=
  2 * (-7 * x ^ 2 + 6 * x - 1) * (-14 * x + 6) - 20 * x ^ 4

private def tan {K : Type*} [Field K] (x y u v : K) :=
  v ^ 2 + (-14 * x + 6) * u * v + (10 * x ^ 3 - 7 * y) * u ^ 2

private theorem roots {K : Type*} [Field K] {x y : K} (z : sing x y) : H x = 0 ∧ dH x = 0 := by
  obtain ⟨f, fx, fy⟩ := z; unfold H dH; unfold F at f; unfold dx at fx; unfold dy at fy;
  constructor
  · linear_combination (2 * y - 7 * x ^ 2 + 6 * x - 1) * fy - 4 * f
  · linear_combination 2 * (-14 * x + 6) * fy - 4 * fx

private theorem restrict {K : Type*} [Field K] {x y : K} (h : sing x y) :
    (2 : K) = 0 ∨ (3 : K) = 0 ∨ (5 : K) = 0 ∨ (37 : K) = 0 := by
  obtain ⟨u, v⟩ := roots h; unfold H at u; unfold dH at v;
  have e : (33300 : K) = 0 := by
    linear_combination
      (20499820 * x ^ 3 - 195945256 * x ^ 2 + 210991748 * x - 51854028) * u +
        (-4099964 * x ^ 4 + 49233963 * x ^ 3 - 74211087 * x ^ 2 + 33403807 * x - 4323944) * v
  have z : (2 : K) ^ 2 * 3 ^ 2 * 5 ^ 2 * 37 = 0 := by norm_num1; exact e
  simpa [mul_eq_zero, or_assoc] using z

private theorem charTwo {K : Type*} [Field K] {x y : K} (h : sing x y) (p : (2 : K) = 0) :
    False := by
  obtain ⟨u, v, w⟩ := h; unfold F at u; unfold dx at v; unfold dy at w
  have ex : (x - 1) ^ 2 = 0 := by linear_combination -w + (y - 3 * x ^ 2 + 2 * x) * p
  have xe : x = 1 := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ex); subst x
  have ey : (y - 1) ^ 2 = 0 := by linear_combination u
  have ye : y = 1 := sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ey); subst y
  have no : (1 : K) = 0 := by linear_combination v + 2 * p
  exact one_ne_zero no

private theorem chi3 {K : Type*} [Field K] (p : (3 : K) = 0) (x y : K) :
    sing x y ↔ x = 1 ∧ y = 1 := by
  constructor
  · intro h; obtain ⟨u, v⟩ := roots h; have w := h.2.2; unfold dy at w; unfold H at u;
    unfold dH at v
    have ex : x = 1 := by
      linear_combination
        (-x ^ 2 - 1) * u + (-x ^ 3 - x ^ 2 + 1) * v +
          (-8 * x ^ 7 + 75 * x ^ 6 - 48 * x ^ 5 - 11 * x ^ 4 - 68 * x ^ 3 + 97 * x ^ 2 -
                37 * x +
              4) *
            p
    subst x; refine ⟨rfl, ?_⟩; linear_combination 2 * w + (1 - y) * p
  · rintro ⟨rfl, rfl⟩; unfold sing F dx dy;
    exact
      ⟨by linear_combination (0) * p, by linear_combination (-1) * p, by
        linear_combination (0) * p⟩

private theorem chi5 {K : Type*} [Field K] (p : (5 : K) = 0) (x y : K) :
    sing x y ↔ x = 4 ∧ y = 2 := by
  constructor
  · intro h; obtain ⟨u, v⟩ := roots h; have w := h.2.2; unfold dy at w; unfold H at u;
    unfold dH at v
    have ex : x = 4 := by
      linear_combination
        (-2 * x - 1) * u + (2 * x ^ 3 - 2 * x ^ 2 + 2 * x - 1) * v +
          (8 * x ^ 7 - 88 * x ^ 6 + 206 * x ^ 5 - 247 * x ^ 4 + 188 * x ^ 3 - 90 * x ^ 2 +
                23 * x -
              3) *
            p
    subst x; refine ⟨rfl, ?_⟩; linear_combination 3 * w + (53 - y) * p
  · rintro ⟨rfl, rfl⟩; unfold sing F dx dy;
    exact
      ⟨by linear_combination (170) * p, by linear_combination (236) * p, by
        linear_combination (-17) * p⟩

private theorem chi37 {K : Type*} [Field K] (p : (37 : K) = 0) (x y : K) :
    sing x y ↔ x = 7 ∧ y = 3 := by
  constructor
  · intro h; obtain ⟨u, v⟩ := roots h; have w := h.2.2; unfold dy at w; unfold H at u;
    unfold dH at v
    have ex : x = 7 := by
      linear_combination
        (7 * x ^ 2 + 11 * x - 13) * u + (6 * x ^ 3 + 9 * x ^ 2 - 15 * x + 18) * v +
          (4 * x ^ 7 - 35 * x ^ 6 - 15 * x ^ 5 + 167 * x ^ 4 - 262 * x ^ 3 + 187 * x ^ 2 -
                58 * x +
              6) *
            p
    subst x; refine ⟨rfl, ?_⟩; linear_combination 19 * w + (155 - y) * p
  · rintro ⟨rfl, rfl⟩; unfold sing F dx dy;
    exact
      ⟨by linear_combination (430) * p, by linear_combination (317) * p, by
        linear_combination (-8) * p⟩

private theorem locus {K : Type*} [Field K] (x y : K) :
    sing x y ↔
      ((3 : K) = 0 ∧ x = 1 ∧ y = 1) ∨
        ((5 : K) = 0 ∧ x = 4 ∧ y = 2) ∨ ((37 : K) = 0 ∧ x = 7 ∧ y = 3) := by
  constructor
  · intro h; rcases restrict h with p | p | p | p
    · exact False.elim (charTwo h p)
    · exact Or.inl ⟨p, (chi3 p _ _).mp h⟩
    · exact Or.inr (Or.inl ⟨p, (chi5 p _ _).mp h⟩)
    · exact Or.inr (Or.inr ⟨p, (chi37 p _ _).mp h⟩)
  · rintro (⟨p, e⟩ | ⟨p, e⟩ | ⟨p, e⟩)
    · exact (chi3 p _ _).mpr e
    · exact (chi5 p _ _).mpr e
    · exact (chi37 p _ _).mpr e

/-- **Singular fibres of the minus-one five-torsion model**

For $F(x,y)=y^2+(-7x^2+6x-1)y+x^5$, simultaneous vanishing of $F,F_x,F_y$ occurs
exactly at $(1,1)$ in characteristic 3, $(4,2)$ in characteristic 5 and $(7,3)$ in
characteristic 37, even after field extension. The second chart with $u=1/x,v=y/x^3$ is
$v^2+(-7u+6u^2-u^3)v+u=0$. At its only point over $u=0$ the derivative in $u$ is 1.
At the three singular points the quadratic parts in displacements $(a,b)$ are,
respectively, $ab+b^2,a^2+b^2,5a^2+19ab+b^2$. Their slopes in the prime field are
$0,2$ in characteristic 3, $2,3$ in characteristic 5 and none in characteristic 37.

Source: Tim Dokchitser, Rob de Jeu and Don Zagier, [Numerical verification of Beilinson’s conjecture for K₂ of hyperelliptic curves](https://arxiv.org/pdf/math/0405040#page=27),
Example 10.1, p. 27, at $b=-1$. The singular points and tangent directions concern this model. -/
public theorem singular_fibres_of_the_minus_one_five_torsion_model (K : Type*) [Field K] :
    let f (x y : K) := y ^ 2 + (-7 * x ^ 2 + 6 * x - 1) * y + x ^ 5
    let fx (x y : K) := (-14 * x + 6) * y + 5 * x ^ 4
    let fy (x y : K) := 2 * y - 7 * x ^ 2 + 6 * x - 1
    let q (x y a b : K) := b ^ 2 + (-14 * x + 6) * a * b + (10 * x ^ 3 - 7 * y) * a ^ 2
    let g (u v : K) := v ^ 2 + (-7 * u + 6 * u ^ 2 - u ^ 3) * v + u
    let gu (u v : K) := (-7 + 12 * u - 3 * u ^ 2) * v + 1
    (∀ x y : K,
        (f x y = 0 ∧ fx x y = 0 ∧ fy x y = 0) ↔
          ((3 : K) = 0 ∧ x = 1 ∧ y = 1) ∨
            ((5 : K) = 0 ∧ x = 4 ∧ y = 2) ∨ ((37 : K) = 0 ∧ x = 7 ∧ y = 3)) ∧
      (∀ x y : K, x ≠ 0 → g (1 / x) (y / x ^ 3) = f x y / x ^ 6) ∧
        (∀ v : K, g 0 v = 0 ↔ v = 0) ∧
          gu 0 0 = 1 ∧
            (∀ x y a b t : K,
                f (x + t * a) (y + t * b) =
                  f x y + t * (fx x y * a + fy x y * b) + t ^ 2 * q x y a b +
                    t ^ 3 *
                      (10 * x ^ 2 * a ^ 3 - 7 * a ^ 2 * b + 5 * t * x * a ^ 4 +
                        t ^ 2 * a ^ 5)) ∧
              ((3 : K) = 0 → ∀ a b, q 1 1 a b = a * b + b ^ 2) ∧
                ((5 : K) = 0 → ∀ a b, q 4 2 a b = a ^ 2 + b ^ 2) ∧
                  ((37 : K) = 0 → ∀ a b, q 7 3 a b = 5 * a ^ 2 + 19 * a * b + b ^ 2) ∧
                    univ.filter (fun z : ZMod 3 ↦ z + z ^ 2 = 0) = {0, 2} ∧
                      univ.filter (fun z : ZMod 5 ↦ 1 + z ^ 2 = 0) = { 2, 3 } ∧
                        univ.filter (fun z : ZMod 37 ↦ 5 + 19 * z + z ^ 2 = 0) = ∅ := by
  intro f fx fy q g gu; refine ⟨locus, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h; unfold g f; field_simp
  · intro v; simp [g]
  · simp [gu]
  · intro x y a b t; dsimp [f, fx, fy, q]; ring
  · intro p a b; unfold q; linear_combination (a ^ 2 - 3 * a * b) * p
  · intro p a b; unfold q; linear_combination (125 * a ^ 2 - 10 * a * b) * p
  · intro p a b; unfold q; linear_combination (92 * a ^ 2 - 3 * a * b) * p
  all_goals decide +kernel

end MetaMathlibExt
