/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Statewise risk sharing and the certainty-equivalent frontier -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.InsuredPairFrontier
open Finset Real

/-- **Cash certainty equivalent at unit absolute risk aversion.** A state-contingent
endowment $x_s$ has certainty equivalent $-\log\sum_s p_s e^{-x_s}$. Both agents use the
same strictly positive probability weights and may make unrestricted bilateral transfers
in each state. A deterministic cash transfer raises this equivalent by the amount paid.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, pp. 210–211, treats two-agent bargaining.
The exponential certainty equivalent used for insuring aggregate endowment is defined here. -/
def ce {I : Type*} [Fintype I] (p x : I → ℝ) := -log (∑ i, p i * exp (-x i))

private theorem pairBound {I : Type*} [Fintype I] (w z : I → ℝ)
    (pw : ∀ i, 0 < w i) (pz : ∀ i, 0 < z i) :
    let a := ∑ i, w i * z i; let b := ∑ i, w i / z i; let m := ∑ i, w i
    m ^ 2 ≤ a * b ∧ (m ^ 2=a * b ↔ ∀ i j, z i=z j) := by
  intro a b m
  let G := fun i j => (w i * w j) * (z i - z j) ^ 2 / (z i * z j)
  have gn i j : 0 ≤ G i j := div_nonneg (mul_nonneg (mul_nonneg (pw i).le (pw j).le)
    (sq_nonneg _)) (mul_pos (pz i) (pz j)).le
  have ge i j : G i j=w i * z i * (w j / z j) + (w i / z i) * (w j * z j) - (2 * w i) * w j := by
    dsimp [G]; field_simp [(pz i).ne', (pz j).ne']; ring
  have id : (∑ i,∑ j, G i j)=2 * (a * b - m ^ 2) := by
    simp_rw [ge, sum_sub_distrib, sum_add_distrib,← mul_sum,← sum_mul]
    change a * b + b * a - (∑ i, 2 * w i) * m=2 * (a * b - m ^ 2)
    rw [← mul_sum]; change a * b + b * a - 2 * m * m=_; ring
  have g i : 0 ≤ ∑ j, G i j := sum_nonneg (fun j _ => gn i j)
  refine ⟨by linarith [sum_nonneg (s := univ) (fun i _ => g i)], ?_⟩; constructor
  · intro eq i j; have zero : (∑ i,∑ j, G i j)=0 := by linarith only [id, eq]
    have row := (sum_eq_zero_iff_of_nonneg (fun i _ => g i)).1 zero i (mem_univ i)
    have entry := (sum_eq_zero_iff_of_nonneg (fun j _ => gn i j)).1 row j (mem_univ j)
    by_contra ne; have h : 0 < G i j := div_pos (mul_pos (mul_pos (pw i) (pw j))
        (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) (mul_pos (pz i) (pz j)); linarith
  · intro eq; have zero : ∀ i j, G i j=0 := fun i j => by simp [G, eq i j]
    simp only [zero, sum_const_zero] at id; linarith

/-- **Efficient sharing is half the aggregate risk plus cash.** For a fixed aggregate
endowment $T$, put $C$ equal to the certainty equivalent of $T/2$. Every division between
the two agents gives total certainty equivalent at most $2C$, with equality exactly
when the first agent receives $T_s/2+k$ at every state for one constant $k$. Those
allocations give equivalents $C+k$ and $C-k$. Given outside equivalents $u,v$, the
individually rational efficient transfers are exactly $u-C≤k≤C-v$, so some acceptable
allocation exists exactly when $u+v≤2C$. All states have positive mass; negative incomes
are allowed and the claim concerns unrestricted state-contingent sharing.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.4, pp. 210–211, models gains relative to a
disagreement point. The certainty-equivalent sharing frontier is proved here. -/
theorem frontier {I : Type*} [Fintype I] [Nonempty I] (p T : I → ℝ) (pw : ∀ i, 0 < p i)
    (total : ∑ i, p i = 1) (u v : ℝ) :
    let half := fun i => T i / 2; let C := ce p half
    let other := fun (x : I → ℝ) i => T i - x i
    (∀ x, ce p x + ce p (other x) ≤ 2 * C ∧ (ce p x + ce p (other x)=2 * C ↔
      ∃ k : ℝ,∀ i, x i=half i + k)) ∧
      (∀ k : ℝ, ce p (fun i => half i + k)=C + k ∧ ce p (fun i => half i - k)=C - k ∧
        (u ≤ C + k ∧ v ≤ C - k ↔ k ∈ Set.Icc (u - C) (C - v))) ∧
      ((∃ x, u ≤ ce p x ∧ v ≤ ce p (other x)) ↔ u + v ≤ 2 * C) ∧ ce p (fun _ => 0)=0 := by
  classical
  intro half C other
  let w := fun i => p i * exp (-half i); let m := ∑ i, w i
  have pp i : 0 < w i := mul_pos (pw i) (exp_pos _)
  have mp : 0 < m := sum_pos (fun i _ => pp i) univ_nonempty
  have shift k : ce p (fun i => half i + k)=C + k := by
    dsimp [ce, C]; simp_rw [neg_add, exp_add,← mul_assoc,← sum_mul]
    rw [log_mul mp.ne' (exp_pos _).ne', log_exp]; ring
  have bound x : ce p x + ce p (other x) ≤ 2 * C ∧ (ce p x + ce p (other x)=2 * C ↔
      ∃ k : ℝ,∀ i, x i=half i + k) := by
    let z := fun i => exp (half i - x i)
    let a := ∑ i, w i * z i; let b := ∑ i, w i / z i
    have ap : 0 < a := sum_pos (fun i _ => mul_pos (pp i) (exp_pos _)) univ_nonempty
    have bp : 0 < b := sum_pos (fun i _ => div_pos (pp i) (exp_pos _)) univ_nonempty
    have i₁ i : w i * z i=p i * exp (-x i) := by
      dsimp [w, z]; rw [mul_assoc,← exp_add]; congr 2; ring
    have i₂ i : w i / z i=p i * exp (-other x i) := by
      dsimp [w, z, other, half]; rw [mul_div_assoc,← exp_sub]; congr 2; ring
    have eq : ce p x + ce p (other x)= -log (a * b) := by
      rw [log_mul ap.ne' bp.ne']; dsimp [ce, a, b]; simp_rw [i₁, i₂]; ring
    have eqC : 2 * C= -log (m ^ 2) := by rw [log_pow]; dsimp [C, ce, m, w]; ring
    obtain ⟨le, iff⟩ := pairBound w z pp (fun i => exp_pos _)
    change m ^ 2 ≤ a * b at le; rw [eq, eqC]
    refine ⟨neg_le_neg (log_le_log (sq_pos_of_pos mp) le), ?_⟩
    rw [neg_inj]
    have inj : log (a * b)=log (m ^ 2) ↔ a * b=m ^ 2 :=
      ⟨log_injOn_pos (mul_pos ap bp) (sq_pos_of_pos mp), congrArg log⟩
    rw [inj]
    constructor
    · intro e; have same := iff.mp e.symm; obtain ⟨i⟩ := ‹Nonempty I›; refine ⟨x i - half i, ?_⟩
      intro j; have h := exp_injective (same i j); change half i - x i=half j - x j at h; linarith
    · rintro ⟨k, all⟩; apply Eq.symm; apply iff.mpr; intro i j; dsimp [z]; rw [all i, all j]; simp
  refine ⟨bound, ?_, ?_, ?_⟩
  · intro k; refine ⟨shift k, by simpa [sub_eq_add_neg] using shift (-k), ?_⟩
    change _ ↔ _ ∧ _; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · constructor
    · rintro ⟨x, lo, hi⟩; linarith [(bound x).1]
    · intro feasible; let k := u - C
      refine ⟨fun i => half i + k, by rw [shift]; dsimp [k]; linarith, ?_⟩
      have e : other (fun i => half i + k)=fun i => half i + (-k) := by
        funext i; dsimp [other, half]; ring
      rw [e, shift]; dsimp [k]; linarith
  · simp [ce, total]

end MathlibExt.GameTheory.InsuredPairFrontier
