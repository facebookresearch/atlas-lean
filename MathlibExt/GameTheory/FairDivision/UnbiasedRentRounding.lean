/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Sharp envy costs of unbiased integer rent rounding -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UnbiasedRentRounding
open Finset

/-- **Largest realized envy in the two-room instance.** Both tenants value room one at
$2f$ more than room two. One is assigned each. Relative to a common integer base rent,
room prices are $k$ and $-k$, so each draw preserves total rent. Net utilities across
the two rooms, up to the common base, are $2f-k$ and $k$. Each tenant's envy is the
positive part of the other's net utility minus its own. At the fractional offset $f$
both tenants are indifferent. A sufficiently large common base makes all realized rents
nonnegative on any finite support without changing envy.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, defines demand at
posted prices.
The exact-sum integer rounding and its realized loss are defined here. -/
def envy (f : ℝ) (k : ℤ) := let left := 2 * f - (k : ℝ); let right := (k : ℝ)
  max (max 0 (right - left)) (max 0 (left - right))

/-- **Unbiased exact-budget rounding can force nearly two units of realized envy.**
Let $0<f<1/2$. In any finite lottery with strictly positive weights totaling one and
integer offsets of mean $f$, the expected largest envy is at least $4f(1-f)$. Equality
holds exactly when every offset is zero or one; assigning masses $1-f$ and $f$ to these
points attains the bound. Every unbiased lottery has some outcome with envy at least
$2(1-f)$. In contrast the deterministic offset zero has envy $2f$: for any positive
tolerance it can have less envy than the tolerance while the compulsory bad outcome
exceeds two minus that tolerance. Here one unit is one rent tick, not the total rent.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 17.2.1, p. 301, compares utility
net of price.
The sharp lottery bound and its equality and tail cases are proved here. -/
theorem rounding {I : Type*} [Fintype I] (f : ℝ) (frac : f ∈ Set.Ioo 0 (1 / 2))
    (p : I → ℝ) (k : I → ℤ) (pos : ∀ i, 0 < p i) (mass : ∑ i, p i = 1)
    (mean : ∑ i, p i * (k i : ℝ) = f) :
    let E := ∑ i, p i * envy f (k i)
    4 * f * (1 - f) ≤ E ∧ (E=4 * f * (1 - f) ↔ ∀ i, k i=0 ∨ k i=1) ∧
      (1 - f) * envy f 0 + f * envy f 1=4 * f * (1 - f) ∧ (∃ i, 2 * (1 - f) ≤ envy f (k i)) ∧
      ∀ e>0,∃ g ∈ Set.Ioo (0 : ℝ) (1 / 2), envy g 0<e ∧ 2 - e<envy g 1 := by
  classical
  intro E
  let line := fun z : ℤ => 2 * f + 2 * (1 - 2 * f) * (z : ℝ)
  have cert z : line z ≤ envy f z ∧ (envy f z=line z ↔ z=0 ∨ z=1) := by
    by_cases neg : z≤0
    · have zr : (z : ℝ) ≤ 0 := by exact_mod_cast neg
      have v : envy f z=2 * f - 2 * (z : ℝ) := by dsimp [envy]; grind [frac.1]
      rw [v]; dsimp [line]
      have gap := mul_nonpos_of_nonneg_of_nonpos (by linarith [frac.2] : 0≤1 - f) zr
      refine ⟨by linarith only [gap], ?_, ?_⟩
      · intro eq; left; by_contra ne
        have lt : (z : ℝ)<0 := by exact_mod_cast (lt_of_le_of_ne neg ne)
        nlinarith only [eq, mul_neg_of_pos_of_neg (by linarith [frac.2] : 0<1 - f) lt]
      · rintro (rfl|rfl) <;> norm_num at *
    · have one : 1≤z := by omega
      have zr : (1 : ℝ) ≤ z := by exact_mod_cast one
      have v : envy f z=2 * (z : ℝ) - 2 * f := by dsimp [envy]; grind [frac.2]
      rw [v]; dsimp [line]
      have gap := mul_nonneg frac.1.le (sub_nonneg.mpr zr)
      refine ⟨by linarith only [gap], ?_, ?_⟩
      · intro eq; right; by_contra ne
        have lt : (1 : ℝ)<z := by exact_mod_cast (lt_of_le_of_ne one (Ne.symm ne))
        nlinarith only [eq, mul_pos frac.1 (sub_pos.mpr lt)]
      · rintro (rfl|rfl) <;> norm_num at *; ring
  have linear : (∑ i, p i * line (k i))=4 * f * (1 - f) := by
    calc
      _ = ∑ i, (2 * f * p i + 2 * (1 - 2 * f) * (p i * (k i : ℝ))) := by
        apply sum_congr rfl; intro i _; dsimp [line]; ring
      _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum, mass, mean]; ring
  have lo i : p i * line (k i) ≤ p i * envy f (k i) :=
    mul_le_mul_of_nonneg_left (cert _).1 (pos i).le
  refine ⟨linear ▸ sum_le_sum (fun i _ => lo i), ?_, ?_, ?_, ?_⟩
  · rw [← linear]; dsimp only [E]; constructor
    · intro eq i; have e := (sum_eq_sum_iff_of_le (fun i _ => lo i)).1 eq.symm i (mem_univ i)
      exact (cert _).2.1 (mul_left_cancel₀ (pos i).ne' e).symm
    · intro h; apply sum_congr rfl; intro i _; rw [(cert _).2.2 (h i)]
  · dsimp [envy]; push_cast; grind [frac.1, frac.2]
  · by_contra! none
    have nonpos i : k i≤0 := by
      by_contra! greater; have z : (1 : ℝ) ≤ k i := by exact_mod_cast (show 1≤k i by omega)
      have v := none i; dsimp [envy] at v; grind [frac.2]
    have sum := sum_nonpos (s := (univ : Finset I)) (fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (pos i).le (show (k i : ℝ)≤0 by exact_mod_cast nonpos i))
    rw [mean] at sum; exact frac.1.not_ge sum
  · intro e ep; let g := min (e / 4) (1 / 4)
    have small : g ≤ e / 4 := min_le_left ..; have bounded : g ≤ 1 / 4 := min_le_right ..
    have gp : 0<g := lt_min (by positivity) (by norm_num)
    refine ⟨g,⟨gp, by linarith⟩, ?_, ?_⟩ <;> dsimp [envy] <;> push_cast <;> grind

end MathlibExt.GameTheory.UnbiasedRentRounding
