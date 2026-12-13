/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Short integral relations compatible with a genus-two regulator computation -/

namespace MetaMathlibExt
private def r (a b c : ℤ) :=
  -519837 * a - 6055409 * b - 8191279 * c

private def s (a b c : ℤ) :=
  3243279 * a - 869701 * b + 1915254 * c

private def ok (a b c : ℤ) :=
  2 * |r a b c| ≤ |a| + |b| + |c| ∧ 2 * |s a b c| ≤ |a| + |b| + |c|

private theorem notzero {x : ℤ} (h : x ≠ 0) : x ≤ -1 ∨ 1 ≤ x := by omega

private theorem short (a b c : ℤ) (ha : |a| ≤ 60) (hb : |b| ≤ 60) (hc : |c| ≤ 60) :
    ok a b c ↔
      (a, b, c) = (0, 0, 0) ∨ (a, b, c) = (41, 56, -44) ∨ (a, b, c) = (-41, -56, 44) := by
  constructor
  · rintro ⟨u, v⟩; have uu : |r a b c| ≤ 90 := by omega
    have vv : |s a b c| ≤ 90 := by omega
    obtain ⟨ru, rt⟩ := abs_le.mp uu; obtain ⟨su, st⟩ := abs_le.mp vv
    obtain ⟨al, ah⟩ := abs_le.mp ha; obtain ⟨bl, bh⟩ := abs_le.mp hb
    let A : ℤ := -660 * a + 484 * b + c; let B : ℤ := 56 * a - 41 * b;
    let C : ℤ := -15 * a + 11 * b
    have cl : -1560 ≤ C := by dsimp [C]; omega
    have ch : C ≤ 1560 := by dsimp [C]; omega
    have key : 456668275698 * B = 1915254 * r a b c + 8191279 * s a b c - 162677923 * C := by
      dsimp [B, C, r, s]; ring
    have b0 : B = 0 := by
      by_contra h
      rcases notzero h with l | l <;> linarith only [key, ru, rt, su, st, cl, ch, l]
    have k1 : r a b c = -8191279 * A - 96549342 * B + 55 * C := by unfold A B C r; ring
    rw [b0, mul_zero, sub_zero] at k1
    have a0 : A = 0 := by
      by_contra h
      rcases notzero h with l | l <;> linarith only [k1, ru, rt, cl, ch, l]
    have e1 : a = 11 * B + 41 * C := by dsimp [B, C]; ring
    have e2 : b = 15 * B + 56 * C := by dsimp [B, C]; ring
    have e3 : c = A - 44 * C := by dsimp [A, C]; ring
    rw [b0, mul_zero, zero_add] at e1 e2
    rw [a0, zero_sub] at e3
    have low : -1 ≤ C := by clear * - e1 al; omega
    have high : C ≤ 1 := by clear * - e1 ah; omega
    have cases : C = -1 ∨ C = 0 ∨ C = 1 := by clear * - low high; omega
    rcases cases with eq | eq | eq <;> simp only [eq] at e1 e2 e3 <;> norm_num at e1 e2 e3 <;>
      simp [e1, e2, e3]
  · rintro (e | e | e) <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;>
        unfold ok <;>
      decide

private def close (p u : Fin 3 → ℝ) :=
  ∀ i, |p i - u i| ≤ 1 / 2

private def dot (p : Fin 3 → ℝ) (a b c : ℝ) :=
  p 0 * a + p 1 * b + p 2 * c

private theorem box (u : Fin 3 → ℝ) (a b c : ℝ) :
    (∃ p : Fin 3 → ℝ, close p u ∧ dot p a b c = 0) ↔ 2 * |dot u a b c| ≤ |a| + |b| + |c| := by
  constructor
  · rintro ⟨p, h, z⟩;
    have e : dot u a b c = (u 0 - p 0) * a + (u 1 - p 1) * b + (u 2 - p 2) * c := by
      unfold dot at *; linear_combination z
    rw [e];
    have bound (j : Fin 3) (v : ℝ) : |(u j - p j) * v| ≤ (1 / 2) * |v| := by
      rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)
    linarith [abs_add_le ((u 0 - p 0) * a + (u 1 - p 1) * b) ((u 2 - p 2) * c),
      abs_add_le ((u 0 - p 0) * a) ((u 1 - p 1) * b), bound 0 a, bound 1 b, bound 2 c]
  · intro h; let N := |a| + |b| + |c|; by_cases nz : N = 0
    · have d : dot u a b c = 0 := by
        apply abs_eq_zero.mp; apply le_antisymm _ (abs_nonneg _)
        change _ ≤ N at h; linarith
      exact ⟨u, fun _ ↦ by norm_num, d⟩
    · have np : 0 < N := lt_of_le_of_ne (by dsimp [N]; positivity) (Ne.symm nz)
      let q := dot u a b c / N;
      have ql : |q| ≤ 1 / 2 := by
        unfold q; rw [abs_div, abs_of_pos np, div_le_iff₀ np]
        change _ ≤ N at h; linarith
      let V : Fin 3 → ℝ := ![a, b, c]; let sg (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
      have sv (x : ℝ) : sg x * x = |x| := by
        unfold sg
        split_ifs with h <;> simp_all [abs_of_nonneg, abs_of_neg]
      refine ⟨fun i ↦ u i - q * sg (V i), ?_, ?_⟩
      · intro i; rw [sub_sub_cancel_left]; simp only [abs_neg, abs_mul];
        have one : |sg (V i)| = 1 := by unfold sg; split_ifs <;> norm_num
        simpa [one] using ql
      · change (u 0 - q * sg a) * a + (u 1 - q * sg b) * b + (u 2 - q * sg c) * c = 0
        calc
          _ = dot u a b c - q * (|a| + |b| + |c|) := by
            unfold dot
            rw [← sv a, ← sv b, ← sv c]; ring
          _ = 0 := by change _ - (dot u a b c / N) * N = 0; field_simp; ring

private theorem compatible (u v : Fin 3 → ℝ) (a b c : ℝ) :
    (∃ p q : Fin 3 → ℝ, close p u ∧ close q v ∧ dot p a b c = 0 ∧ dot q a b c = 0) ↔
      2 * |dot u a b c| ≤ |a| + |b| + |c| ∧ 2 * |dot v a b c| ≤ |a| + |b| + |c| := by
  rw [← box, ← box]; constructor
  · rintro ⟨p, q, hp, hq, e, f⟩; exact ⟨⟨p, hp, e⟩, ⟨q, hq, f⟩⟩
  · rintro ⟨⟨p, hp, e⟩, ⟨q, hq, f⟩⟩; exact ⟨p, q, hp, hq, e, f⟩

private def lat (x y : ℚ) :=
  ∃ i j k : ℤ, x = i - 35 * (k : ℚ) / 2 ∧ y = j + 3 * (k : ℚ) / 2

private def integerPair (x y : ℚ) :=
  ∃ i j : ℤ, x = i ∧ y = j

private theorem cosets (x y : ℚ) :
    lat x y ↔ integerPair x y ∨ integerPair (x + 35 / 2) (y - 3 / 2) := by
  constructor
  · rintro ⟨i, j, k, rfl, rfl⟩; rcases Int.even_or_odd k with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact Or.inl ⟨i - 35 * n, j + 3 * n, by push_cast; ring, by push_cast; ring⟩
    · exact Or.inr ⟨i - 35 * n, j + 3 * n, by push_cast; ring, by push_cast; ring⟩
  · rintro (⟨i, j, e, f⟩ | ⟨i, j, e, f⟩)
    · exact ⟨i, j, 0, by simpa using e, by simpa using f⟩
    · exact ⟨i, j, 1, by push_cast; linarith, by push_cast; linarith⟩

private theorem disjoint (x y : ℚ) :
    ¬(integerPair x y ∧ integerPair (x + 35 / 2) (y - 3 / 2)) := by
  rintro ⟨⟨i, j, rfl, rfl⟩, k, l, _, e⟩; have f : (2 : ℚ) * j - 3 = 2 * l := by linarith
  have g : (2 : ℤ) * j - 3 = 2 * l := by exact_mod_cast f
  omega

/-- **Bounded relations for the rounded genus-two regulator**

Consider $y^2+(-7x^2+6x-1)y+x^5=0$. In millionths the two approximate regulator vectors
are $u=(-519837,-6055409,-8191279)$ and $v=(3243279,-869701,1915254)$.
Allow an error of at most $1/2$ in each coordinate, in the same units. A vector $w$ is
orthogonal to a possible perturbation of each precisely when $2|u\cdot w|,2|v\cdot w|$
are at most $\|w\|_1$. For integer coordinates bounded by 60 in absolute value this
leaves only zero and $\pm(41,56,-44)$. The dot products for the positive orientation
are 55 and 7, not zero. The integral basis $(0,0,1),(11,15,0),(41,56,-44)$ has
determinant 1. The coordinates of $(1,1,1)$ become $(-175,15,-4)$. If the third
basis direction is set to zero, adjoining one tenth of this vector extends the surviving
integer lattice by a single nontrivial coset, represented by $(-35/2,3/2)$.
This is a compatibility calculation, not a proof of a relation among the symbols.

Source: Tim Dokchitser, Rob de Jeu and Don Zagier, [Numerical verification of Beilinson’s conjecture for K₂ of hyperelliptic curves](https://arxiv.org/pdf/math/0405040#page=28),
Example 10.1, (10.2)–(10.3), p. 28. The precision model is an explicit assumption. -/
public theorem bounded_relations_for_the_rounded_genus_two_regulator :
    let u : Fin 3 → ℝ := ![-519837, -6055409, -8191279]
    let v : Fin 3 → ℝ := ![3243279, -869701, 1915254]
    let d (p : Fin 3 → ℝ) (a b c : ℝ) := p 0 * a + p 1 * b + p 2 * c
    let near (p q : Fin 3 → ℝ) := ∀ i, |p i - q i| ≤ 1 / 2
    let l (a b c : ℤ) := |a| + |b| + |c|
    let z (x y : ℚ) := ∃ i j : ℤ, x = i ∧ y = j
    (∀ a b c : ℝ,
        (∃ p q : Fin 3 → ℝ, near p u ∧ near q v ∧ d p a b c = 0 ∧ d q a b c = 0) ↔
          2 * |d u a b c| ≤ |a| + |b| + |c| ∧ 2 * |d v a b c| ≤ |a| + |b| + |c|) ∧
      (∀ a b c : ℤ,
          |a| ≤ 60 →
            |b| ≤ 60 →
              |c| ≤ 60 →
                ((2 * |-519837 * a - 6055409 * b - 8191279 * c| ≤ l a b c ∧
                    2 * |3243279 * a - 869701 * b + 1915254 * c| ≤ l a b c) ↔
                  (a, b, c) = (0, 0, 0) ∨
                    (a, b, c) = (41, 56, -44) ∨ (a, b, c) = (-41, -56, 44))) ∧
        (d u 41 56 (-44), d v 41 56 (-44)) = (55, 7) ∧
          (!![0, 0, 1; 11, 15, 0; 41, 56, -44] : Matrix (Fin 3) (Fin 3) ℤ).det = 1 ∧
            (!![0, 0, 1; 11, 15, 0; 41, 56, -44] : Matrix (Fin 3) (Fin 3) ℤ).transpose.mulVec
                  (![-175, 15, -4]) =
                ![1, 1, 1] ∧
              (∀ x y : ℚ,
                  (∃ i j k : ℤ, x = i - 35 * (k : ℚ) / 2 ∧ y = j + 3 * (k : ℚ) / 2) ↔
                    z x y ∨ z (x + 35 / 2) (y - 3 / 2)) ∧
                (∀ x y : ℚ, ¬(z x y ∧ z (x + 35 / 2) (y - 3 / 2))) := by
  intro u v d near l z; refine ⟨compatible _ _, short, ?_, ?_, ?_, cosets, disjoint⟩
  · norm_num [d, u, v]
  · norm_num [Matrix.det_fin_three]
  · decide +kernel

end MetaMathlibExt
