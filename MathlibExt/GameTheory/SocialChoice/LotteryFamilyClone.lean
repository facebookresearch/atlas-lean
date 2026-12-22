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

/-! # Dilution and saturation in a random approval-ballot lottery -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.LotteryFamilyClone
open Finset

/-- **Family and rival chances after adding identical approved names.** On each ballot
supporting the family, all $m≥1$ family names appear alongside $a_i$ other approved
names. Ballot $i$ has selection mass $w_i$. Conditional on this ballot the winning name
is uniform among its approved names. The rival has indicator $b_i$ among the other
names. Off-family ballots contribute constant rival probability $r$. The pair records
the chance of a family victory and of a victory by this one rival, respectively.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, specifies an outcome
from a preference profile. The approval-ballot lottery with cloning is defined here. -/
def chances {I : Type*} [Fintype I] (w a b : I → ℝ) (r m : ℝ) :=
  (∑ i, w i * m / (m + a i), r+∑ i, w i * b i / (m + a i))

/-- **Diminishing cloning gains and the exact test for beating a rival.** For finite
nonnegative ballot weights and nonnegative competing counts, let $W$ be the supporting
mass. Rival indicators may more generally be real nonnegative weights at most $a_i$.
At integer size $m≥1$, adding a name gains $\sum_i w_i a_i/((m+a_i)(m+1+a_i))$ in family
probability, with the next gain strictly smaller exactly when a positive-mass ballot
also approves another name. The family-minus-rival lead falls short of $W-r$ by
$\sum_i w_i(a_i+b_i)/(m+a_i)$. A finite family beats the rival strictly exactly when
$W>r$; equality of the limiting masses is insufficient even if all dilution disappears.
The formulas apply without normalizing the weights, so the two chances may be read as
weighted scores instead of probabilities.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns voting
outcomes. The response to cloning and the finite overtaking criterion are proved here. -/
theorem response {I : Type*} [Fintype I] (w a b : I → ℝ) (nw : ∀ i, 0 ≤ w i)
    (nb : ∀ i, 0 ≤ b i) (ba : ∀ i, b i ≤ a i) (r : ℝ) :
    let W := ∑ i, w i; let F := fun k : ℕ => (chances w a b r (k + 1 : ℝ)).1
    let R := fun k : ℕ => (chances w a b r (k + 1 : ℝ)).2; let g := fun k => F (k + 1) - F k
    (∀ k : ℕ, g k=∑ i, w i * a i / ((k + 1 + a i) * (k + 2 + a i)) ∧ g (k + 1) ≤ g k ∧
      (g (k + 1) < g k ↔ ∃ i, 0 < w i ∧ 0 < a i) ∧
      W - r - (F k - R k)=∑ i, w i * (a i + b i) / (k + 1 + a i)) ∧ ((∃ k, R k < F k) ↔ r < W) := by
  classical
  intro W F R g
  have na i := (nb i).trans (ba i)
  let A := fun (k : ℕ) i => w i * a i / (((k : ℝ) + 1 + a i) * (k + 2 + a i))
  have den (k : ℕ) i : 0 < (k : ℝ) + 1 + a i := by have z := na i; positivity
  have step k : g k=∑ i, A k i := by
    dsimp [g, F, chances, A]; push_cast; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    have d := den k i; field_simp [d.ne', show (k : ℝ) + 1 + 1 + a i ≠ 0 by linarith,
      show (k : ℝ) + 2 + a i ≠ 0 by linarith]; ring
  have compare k i : A (k + 1) i ≤ A k i ∧ (A (k + 1) i < A k i ↔ 0 < w i ∧ 0 < a i) := by
    have d := den k i; have e : 0 < (k : ℝ) + 2 + a i := by linarith
    have f : 0 < (k : ℝ) + 3 + a i := by linarith
    dsimp [A]; push_cast; rw [show (k : ℝ) + 1 + 1=(k : ℝ) + 2 by ring,
      show (k : ℝ) + 1 + 2=(k : ℝ) + 3 by ring]
    rw [div_le_div_iff₀ (mul_pos e f) (mul_pos d e), div_lt_div_iff₀ (mul_pos e f) (mul_pos d e)]
    have slope :
        0 < ((k : ℝ) + 2 + a i) * ((k : ℝ) + 3 + a i) - ((k : ℝ) + 1 + a i) * (k + 2 + a i) := by
      nlinarith only [e]
    have n := mul_nonneg (nw i) (na i); constructor
    · nlinarith only [mul_nonneg n slope.le]
    · constructor
      · intro h; constructor
        · by_contra! zero; rw [le_antisymm zero (nw i)] at h; simp at h
        · by_contra! zero; rw [le_antisymm zero (na i)] at h; simp at h
      · rintro ⟨x, y⟩; nlinarith only [mul_pos (mul_pos x y) slope]
  have diff k : W - r - (F k - R k)=∑ i, w i * (a i + b i) / ((k : ℝ) + 1 + a i) := by
    dsimp [W, F, R, chances]
    rw [show ∀ x y z t : ℝ, x - y - (z - (y + t))=x - z + t by intros; ring,
      ← sum_sub_distrib,← sum_add_distrib]; apply sum_congr rfl; intro i _
    field_simp [(den k i).ne']; ring
  refine ⟨?_, ?_⟩
  · intro k; refine ⟨step k, ?_, ?_, diff k⟩
    · rw [step, step]; exact sum_le_sum (fun i _ => (compare k i).1)
    · rw [step, step]; constructor
      · intro lt; by_contra! no
        exact lt.not_ge (sum_le_sum (fun i _ => le_of_not_gt (fun h =>
          (no i ((compare k i).2.1 h).1).not_gt ((compare k i).2.1 h).2)))
      · rintro ⟨i, x, y⟩
        exact sum_lt_sum (fun j _ => (compare k j).1) ⟨i, mem_univ _, (compare k i).2.2 ⟨x, y⟩⟩
  · constructor
    · rintro ⟨k, h⟩; have z := sum_nonneg (s := univ) (fun i _ =>
        div_nonneg (mul_nonneg (nw i) (add_nonneg (na i) (nb i))) (den k i).le)
      linarith only [diff k, z, h]
    · intro h; let T := ∑ i, w i * (a i + b i); obtain ⟨k, hk⟩ := exists_nat_gt (T / (W - r))
      have p : 0 < (k : ℝ) + 1 := by positivity
      have bound : ∑ i, w i * (a i + b i) / ((k : ℝ) + 1 + a i) ≤ T / (k + 1) := by
        dsimp [T]; rw [sum_div]; apply sum_le_sum; intro i _
        exact div_le_div_of_nonneg_left (mul_nonneg (nw i) (add_nonneg (na i) (nb i))) p
          (by linarith [na i])
      have small : T / (k + 1) < W - r := (div_lt_iff₀ p).2 (by
        nlinarith only [(div_lt_iff₀ (sub_pos.mpr h)).1 hk, h])
      exact ⟨k, by linarith only [diff k, bound, small]⟩

end MathlibExt.GameTheory.LotteryFamilyClone
