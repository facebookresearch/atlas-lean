/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.TwoD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Heilbronn's triangle function on the unit square

For $n \ge 3$, Heilbronn's triangle function $\Delta(n)$ on the closed unit square $[0,1]^2$ is the
least $t$ such that any $n$ points of the square contain three distinct points spanning a triangle
of unsigned area at most $t$.

## Main definitions

* `EuclideanGeometry.heilbronnTriangle`: the infimum of these thresholds $t$.

## Main statements

* `EuclideanGeometry.abs_orientedTriangleArea_le_half`: a triangle with vertices in the closed unit
  square has unsigned area at most $1/2$.
* `EuclideanGeometry.isLeast_heilbronnTriangle`: for $n \ge 3$ the infimum is attained, so
  $\Delta(n)$ is the least threshold.

## Implementation notes

The unsigned area of the triangle with vertices $a$, $b$, $c$ is the absolute value of
`EuclideanGeometry.orientedTriangleArea a b c`. For $n < 3$ the definition gives $0$, the infimum
of the empty set of real numbers.

## References

* [D. Zakharov, *Upper bounds for Heilbronn's triangle problem in higher dimensions*
  (§1)][zakharov2024heilbronn]
-/

@[expose] public section

open scoped EuclideanGeometry EuclideanSpace

namespace EuclideanGeometry

/-- **Triangles in the unit square have area at most one half.** Let $a$, $b$, $c$ be points of
the closed unit square $[0,1]^2$ in the Euclidean plane, and let $A(a, b, c)$ be the oriented area
of the triangle with vertices $a$, $b$, $c$. Then $|A(a, b, c)| \le 1/2$.

Source: derived here. -/
theorem abs_orientedTriangleArea_le_half {a b c : ℝ²} (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ i, c i ∈ Set.Icc (0 : ℝ) 1) :
    |orientedTriangleArea a b c| ≤ 1 / 2 := by
  have h : orientedTriangleArea a b c =
      (a 0 * (b 1 - c 1) + b 0 * (c 1 - a 1) + c 0 * (a 1 - b 1)) / 2 := by
    rw [orientedTriangleArea_eq_det, Matrix.det_fin_three]
    simp
    ring
  rw [h]
  obtain ⟨ha0, ha0'⟩ := ha 0
  obtain ⟨ha1, ha1'⟩ := ha 1
  obtain ⟨hb0, hb0'⟩ := hb 0
  obtain ⟨hb1, hb1'⟩ := hb 1
  obtain ⟨hc0, hc0'⟩ := hc 0
  obtain ⟨hc1, hc1'⟩ := hc 1
  rw [abs_le]
  constructor <;>
  rcases le_total (a 1) (b 1) with h1 | h1 <;> rcases le_total (b 1) (c 1) with h2 | h2 <;>
  rcases le_total (a 1) (c 1) with h3 | h3 <;> nlinarith

/-- The closed unit square contains `n`-point sets for every `n`. -/
private theorem exists_finset_card_eq_unitSquare (n : ℕ) :
    ∃ S : Finset ℝ², S.card = n ∧ ∀ p ∈ S, ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by
  have hinj : Set.InjOn (fun x : ℝ => !₂[x, 0]) (Set.Icc 0 1) := by
    intro x _ y _ hxy
    simpa using congrArg (fun p : ℝ² => p 0) hxy
  have hinf : {p : ℝ² | ∀ i, p i ∈ Set.Icc (0 : ℝ) 1}.Infinite := by
    refine ((Set.Icc_infinite (zero_lt_one' ℝ)).image hinj).mono ?_
    rintro _ ⟨x, hx, rfl⟩ i
    fin_cases i
    · simpa using hx
    · simp
  obtain ⟨S, hS, hcard⟩ := hinf.exists_subset_card_eq n
  exact ⟨S, hcard, fun p hp => hS hp⟩

/-- **Heilbronn's triangle function on the unit square.** For a natural number $n$, let
$\Delta(n)$ be the infimum of the real numbers $t$ with the following property: every set of $n$
points of the closed unit square $[0,1]^2$ in the Euclidean plane contains three distinct points
$a$, $b$, $c$ with $|A(a, b, c)| \le t$, where $A(a, b, c)$ is the oriented area of the triangle
with vertices $a$, $b$, $c$, so that $|A(a, b, c)|$ is its unsigned area. For $n < 3$ the
definition gives $\Delta(n) = 0$ by convention.

Source: introduced here for every $n$, as the function of [D. Zakharov, *Upper bounds for
Heilbronn's triangle problem in higher dimensions* (§1, opening paragraph)][zakharov2024heilbronn],
which is defined there as the smallest such number for $n$ points of the unit square. -/
noncomputable def heilbronnTriangle (n : ℕ) : ℝ :=
  sInf {t : ℝ | ∀ S : Finset ℝ², S.card = n → (∀ p ∈ S, ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ |orientedTriangleArea a b c| ≤ t}

/-- **Heilbronn's triangle function is a least threshold.** Let $n \ge 3$ and let $\Delta(n)$ be
Heilbronn's triangle function on the unit square. Then $\Delta(n)$ is the least real number $t$
such that every set of $n$ points of the closed unit square $[0,1]^2$ in the Euclidean plane
contains three distinct points spanning a triangle of unsigned area at most $t$.

Source: derived here; the function is that of [D. Zakharov, *Upper bounds for Heilbronn's
triangle problem in higher dimensions* (§1, opening paragraph)][zakharov2024heilbronn]. -/
theorem isLeast_heilbronnTriangle {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {t : ℝ | ∀ S : Finset ℝ², S.card = n → (∀ p ∈ S, ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ |orientedTriangleArea a b c| ≤ t}
      (heilbronnTriangle n) := by
  obtain ⟨S₀, hS₀, hS₀sq⟩ := exists_finset_card_eq_unitSquare n
  have hbdd : BddBelow {t : ℝ | ∀ S : Finset ℝ², S.card = n →
      (∀ p ∈ S, ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ |orientedTriangleArea a b c| ≤ t} := by
    refine ⟨0, fun t ht => ?_⟩
    obtain ⟨a, -, b, -, c, -, -, -, -, h⟩ := ht S₀ hS₀ hS₀sq
    exact (abs_nonneg _).trans h
  have hne : {t : ℝ | ∀ S : Finset ℝ², S.card = n → (∀ p ∈ S, ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) →
      ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        |orientedTriangleArea a b c| ≤ t}.Nonempty := by
    refine ⟨1 / 2, fun S hS hsq => ?_⟩
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (by omega : 2 < S.card)
    exact ⟨a, ha, b, hb, c, hc, hab, hac, hbc,
      abs_orientedTriangleArea_le_half (hsq a ha) (hsq b hb) (hsq c hc)⟩
  refine ⟨fun S hS hsq => ?_, fun t ht => csInf_le hbdd ht⟩
  set D := (S ×ˢ S ×ˢ S).filter
    (fun x : ℝ² × ℝ² × ℝ² => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2) with hD
  have hDne : D.Nonempty := by
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (by omega : 2 < S.card)
    exact ⟨(a, b, c), by simp [hD, ha, hb, hc, hab, hac, hbc]⟩
  obtain ⟨x, hxD, hxmin⟩ :=
    D.exists_min_image (fun x => |orientedTriangleArea x.1 x.2.1 x.2.2|) hDne
  simp only [hD, Finset.mem_filter, Finset.mem_product] at hxD
  obtain ⟨⟨ha, hb, hc⟩, hab, hac, hbc⟩ := hxD
  refine ⟨x.1, ha, x.2.1, hb, x.2.2, hc, hab, hac, hbc, le_csInf hne fun t ht => ?_⟩
  obtain ⟨a, ha', b, hb', c, hc', hab', hac', hbc', h⟩ := ht S hS hsq
  exact (hxmin (a, b, c) (by simp [hD, ha', hb', hc', hab', hac', hbc'])).trans h

end EuclideanGeometry
