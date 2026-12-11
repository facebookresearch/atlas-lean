/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The mirror formulas for continued - fraction convergents

## References

* W. Stein, [*Elementary Number Theory: Primes, Congruences, and Secrets*](https://wstein.org/ent/ent.pdf#page=128),
  January 23, 2017, Exercise 5.1, p. 121; convergent conventions in Definition 5.2.4, p. 97.
-/

namespace GenContFract

private noncomputable abbrev bracket (l : List ℝ) : ℝ := l.foldr (fun a t ↦ a + t⁻¹) 0

private theorem mirrors (g : GenContFract ℝ) (b : ℕ → ℝ) (hg : 0 < g.h) (n : ℕ)
    (h : ∀ i ≤ n, g.s.get? i = some ⟨1, b i⟩ ∧ 0 < b i) :
    0 < g.nums n ∧ 0 < g.nums (n + 1) ∧ 0 < g.dens n ∧ 0 < g.dens (n + 1) ∧
    bracket ((g.h :: (List.range (n + 1)).map b).reverse) = g.nums (n + 1) / g.nums n ∧
    bracket (((List.range (n + 1)).map b).reverse) = g.dens (n + 1) / g.dens n := by
  induction n with
  | zero =>
    have eb := (h 0 le_rfl).1
    have hb := (h 0 le_rfl).2
    have H := contsAux_recurrence eb rfl rfl
    change g.contsAux 2 = ⟨b 0 * g.h + 1 * 1, b 0 * 1 + 1 * 0⟩ at H
    change 0 < g.h ∧ 0 < (g.contsAux 2).a ∧ 0 < (1 : ℝ) ∧ 0 < (g.contsAux 2).b ∧
      b 0 + (g.h + (0 : ℝ)⁻¹)⁻¹ = (g.contsAux 2).a / g.h ∧
      b 0 + (0 : ℝ)⁻¹ = (g.contsAux 2).b / 1
    rw [H]; simp only [mul_one, mul_zero, add_zero, inv_zero, div_one]
    refine ⟨hg, by positivity, zero_lt_one, hb, ?_, trivial⟩
    field_simp
  | succ n ih =>
    obtain ⟨h₀, h₁, k₀, k₁, e₁, e₂⟩ := ih (fun i hi ↦ h i (by omega))
    obtain ⟨eb, hb⟩ := h (n + 1) le_rfl
    have p := nums_recurrence eb rfl rfl
    have q := dens_recurrence eb rfl rfl
    simp only [one_mul] at p q
    have hr : (List.range (n + 2)).map b = (List.range (n + 1)).map b ++ [b (n + 1)] := by
      rw [List.range_succ, List.map_append]; rfl
    have eq1 : bracket ((g.h :: (List.range (n + 2)).map b).reverse) =
        b (n + 1) + (bracket ((g.h :: (List.range (n + 1)).map b).reverse))⁻¹ := by
      rw [hr, ← List.cons_append, List.reverse_append]; rfl
    have eq2 : bracket (((List.range (n + 2)).map b).reverse) =
        b (n + 1) + (bracket (((List.range (n + 1)).map b).reverse))⁻¹ := by
      rw [hr, List.reverse_append]; rfl
    refine ⟨h₁, by rw [p]; positivity, k₁, by rw [q]; positivity, ?_, ?_⟩
    · rw [eq1, e₁, p]; field_simp
    · rw [eq2, e₂, q]; field_simp

/-- **Mirror formulas for convergent numerators and denominators.** Write $p_j,q_j$ for the
standard convergent coordinates of $[a_0;a_1,\ldots,a_{n+1}]$, with positive real digits.
Then $[a_{n+1};\ldots,a_0]=p_{n+1}/p_n$ and $[a_{n+1};\ldots,a_1]=q_{n+1}/q_n$.
Only the indicated finite prefix matters; `b i` is $a_{i+1}$ and `g.h` is $a_0$.

Source: posed as an exercise in W. Stein, [*Elementary Number Theory*](https://wstein.org/ent/ent.pdf#page=128),
January 23, 2017, Exercise 5.1, p. 121, using the coordinates of Definition 5.2.4, p. 97. -/
public theorem convergent_mirror_formulas (g : GenContFract ℝ) (b : ℕ → ℝ) (hg : 0 < g.h)
    (n : ℕ) (h : ∀ i ≤ n, g.s.get? i = some ⟨1, b i⟩ ∧ 0 < b i) :
    let tail := (List.range (n + 1)).map b
    let eval := fun l : List ℝ ↦ l.foldr (fun a t ↦ a + t⁻¹) 0
    eval (g.h :: tail).reverse = g.nums (n + 1) / g.nums n ∧
      eval tail.reverse = g.dens (n + 1) / g.dens n := (mirrors g b hg n h).2.2.2.2

end GenContFract
