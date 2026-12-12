/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! # Stationary revision current on a binary profile square -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RevisionSquareCurrent
open Finset

/-- **Weights of the four binary profiles.** Index the four profiles in cyclic order,
so that consecutive profiles differ by one player's action. On edge $i$ the rate from
$i$ to $i+1$ is $a_i$ and its reverse rate is $b_i$, with indices modulo four. The unnormalized
weight for profile $i$ below is a sum of four products of three rates. Rates are positive;
in continuous time they need not sum to one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §4.4, equation (4.9), p. 87, compares payoffs
along unilateral moves. The four-state revision weights are defined here. -/
def weight (a b : Fin 4 → ℝ) (i : Fin 4) :=
  a (i + 1) * a (i + 2) * a (i + 3) + b i * a (i + 2) * a (i + 3)+
    b i * b (i + 1) * a (i + 3) + b i * b (i + 1) * b (i + 2)

/-- **Stationary law and net current on the revision square.** Normalize the four weights
by their sum $Z$. The result is the unique normalized stationary mass vector: across every
edge the forward mass flow minus the reverse mass flow has the same value. This clockwise
current is $(\prod_i a_i-\prod_i b_i)/Z$. If each edge's rate ratio is the exponential
of its signed unilateral payoff gain, the current is positive exactly when the sum of
clockwise gains is positive, and zero exactly when that sum is zero. Thus the revision
process may be stationary without being reversible.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §4.4, equation (4.9), p. 87, gives the
unilateral differences of an exact potential. The revision law and current are proved here. -/
theorem law (a b : Fin 4 → ℝ) (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i) :
    let Z := ∑ i, weight a b i; let P := fun i => weight a b i / Z
    let J := ((∏ i, a i) - (∏ i, b i)) / Z
    let flux := fun (p : Fin 4 → ℝ) i => p i * a i - p (i + 1) * b i
    (∀ i, 0 < P i) ∧ (∑ i, P i)=1 ∧ (∀ i, flux P i=J) ∧
      (∀ q : Fin 4 → ℝ, ∀ k, (∑ i, q i)=1 → (∀ i, flux q i=k) → q=P ∧ k=J) ∧
      ∀ g : Fin 4 → ℝ, (∀ i, a i / b i=Real.exp (g i)) →
        (0 < J ↔ 0 < ∑ i, g i) ∧ (J=0 ↔ (∑ i, g i)=0) := by
  classical
  intro Z P J flux
  have wp i : 0 < weight a b i := by
    dsimp [weight]; repeat' first | apply add_pos | apply mul_pos | apply ap | apply bp
  have zp : 0 < Z := sum_pos (fun i _ => wp i) univ_nonempty
  have pp i : 0 < P i := div_pos (wp i) zp
  have mass : (∑ i, P i)=1 := by dsimp [P]; rw [← sum_div]; exact div_self zp.ne'
  have balance (i : Fin 4) : weight a b i * a i - weight a b (i + 1) * b i=
      (∏ i, a i) - (∏ i, b i) := by
    fin_cases i <;> norm_num [weight, Fin.prod_univ_four] <;> ring
  have current i : flux P i=J := by
    dsimp [flux, P, J]; field_simp [zp.ne']; linear_combination balance i
  refine ⟨pp, mass, current, ?_, ?_⟩
  · intro q k qm st
    obtain ⟨i, _, minim⟩ := exists_min_image univ (fun i => q i / P i) univ_nonempty
    let c := q i / P i; let r := fun j => q j - c * P j
    have nn j : 0 ≤ r j := sub_nonneg.mpr ((le_div_iff₀ (pp j)).mp (minim j (mem_univ _)))
    have zero : r i=0 := by dsimp [r, c]; field_simp [(pp i).ne']; ring
    have eq j : r j * a j - r (j + 1) * b j=k - c * J := by
      dsimp [r]; specialize st j; have h := current j; dsimp [flux] at st h
      linear_combination st - c * h
    have left := eq i; rw [zero, zero_mul, zero_sub] at left
    have right := eq (i - 1); rw [sub_add_cancel, zero, zero_mul, sub_zero] at right
    have z : k - c * J=0 := le_antisymm (by linarith [mul_nonneg (nn (i + 1)) (bp i).le])
      (by linarith [mul_nonneg (nn (i - 1)) (ap (i - 1)).le])
    have next j (h : r j=0) : r (j + 1)=0 := by
      have v := eq j; rw [h, zero_mul, zero_sub, z, neg_eq_zero, mul_eq_zero] at v
      exact v.resolve_right (bp j).ne'
    have scale j : q j=c * P j := by
      apply sub_eq_zero.mp; change r j=0
      have h₁ := next i zero; have h₂ := next _ h₁; have h₃ := next _ h₂
      fin_cases i <;> fin_cases j <;> first | exact zero | exact h₁ | exact h₂ | exact h₃
    have one : c=1 := by simp_rw [scale,← mul_sum, mass, mul_one] at qm; exact qm
    refine ⟨funext fun j => by rw [scale, one, one_mul], by rw [one, one_mul] at z; linarith⟩
  · intro g odds; have bprod : 0 < ∏ i, b i := prod_pos fun i _ => bp i
    have ratio : (∏ i, a i) / (∏ i, b i)=Real.exp (∑ i, g i) := by
      rw [← prod_div_distrib, Real.exp_sum]; exact prod_congr rfl fun i _ => odds i
    have R : (∏ i, a i)=Real.exp (∑ i, g i) * (∏ i, b i) := (div_eq_iff bprod.ne').1 ratio
    dsimp [J]; rw [div_pos_iff_of_pos_right zp, div_eq_zero_iff];
    simp only [zp.ne', or_false, sub_pos, sub_eq_zero, R];
    constructor
    · rw [← div_lt_iff₀ bprod, div_self bprod.ne', Real.one_lt_exp_iff]
    · rw [← eq_div_iff bprod.ne', div_self bprod.ne', Real.exp_eq_one_iff]

end MathlibExt.GameTheory.RevisionSquareCurrent
