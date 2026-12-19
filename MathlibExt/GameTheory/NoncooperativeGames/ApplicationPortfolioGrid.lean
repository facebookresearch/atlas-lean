/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Equally spaced applications to employers with a shared cutoff -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ApplicationPortfolioGrid
open Finset

/-- **Net value of a portfolio under one common uniform admissions draw.** Employers
are indexed by acceptance probabilities strictly between zero and one; employer $q$
offers wage $1-q$ exactly when the common uniform draw is at most $q$. The worker
takes the highest wage offered or zero if none are available. An increasing list of
$m-1$ employers splits the unit interval into $m$ positive gaps $g_i$ summing to one,
including the no-offer tail. In each gap the wage equals the sum of subsequent gaps.
Each application costs the same fee $c$. The empty list has one gap.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, motivates comparing
actions by their payoffs. The admissions draw and wage schedule are specified here. -/
def pay (m : ℕ) (g : Fin m → ℝ) (c : ℝ) :=
  (∑ i, g i * (∑ j, if i < j then g j else 0)) - ((m : ℝ) - 1) * c

/-- **Adjacent optimal application counts need not share any employer.** For every
integer $k≥2$ set the fee to $1/(2k(k+1))$. Among all finite portfolios, including
no applications, there are exactly two optimal lists. One uses $k-1$ employers and
the other $k$; each divides the whole unit interval into equal gaps. Their interior
application probabilities are disjoint. More precisely any positive list of $m$ gaps
summing to one, $m≥1$, is no better than the uniform $k$-gap list, with equality only
at these two sizes and only for equal gaps. All applications and choices are made
before the uniform draw; the best received offer is taken after it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the best-choice
criterion. The change of the entire best application list is derived here. -/
theorem portfolios (k : ℕ) (many : 2 ≤ k) :
    let c : ℝ := 1 / (2 * k * (k + 1)); let E := fun (m : ℕ) => (1 : ℝ) / m
    let V := pay k (fun _ => E k) c
    (∀ m : ℕ, 0<m → ∀ g : Fin m → ℝ, (∀ i, 0<g i) → (∑ i, g i)=1 →
      pay m g c≤V ∧ (pay m g c=V ↔ (m=k ∨ m=k + 1) ∧ ∀ i, g i=E m)) ∧
      ∀ i j : ℕ, 0 < i → i < k → 0 < j → j < k + 1 → (i : ℝ) / k≠(j : ℝ) / (k + 1) := by
  classical
  intro c E V; have kp : (0 : ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have form m (g : Fin m → ℝ) : 2 * (pay m g c + ((m : ℝ) - 1) * c)=
      (∑ i, g i) ^ 2-∑ i, (g i) ^ 2 := by
    let A := ∑ i,∑ j, if i < j then g i * g j else 0
    have swap : (∑ i,∑ j, if j < i then g i * g j else 0)=A := by
      rw [sum_comm]; dsimp [A]; simp only [mul_comm]
    have z (i j : Fin m) : g i * g j=(if i < j then g i * g j else 0)+
        (if j < i then g i * g j else 0) + (if i=j then (g i) ^ 2 else 0) := by
      rcases lt_trichotomy i j with h | h|h
      · simp [h, h.ne, lt_asymm h]
      · subst j; simp [sq]
      · simp [h, h.ne', lt_asymm h]
    have total := sum_congr (s₁ := univ) rfl
      (fun i _ => sum_congr (s₁ := univ) rfl (fun j _ => z i j))
    simp only [sum_add_distrib, sum_ite_eq, mem_univ,↓reduceIte] at total
    rw [← Fintype.sum_mul_sum, swap] at total
    have v : pay m g c=A - ((m : ℝ) - 1) * c := by dsimp [pay, A]; simp [mul_sum, mul_ite]
    rw [v, pow_two]; linarith only [total]
  have uk : (∑ _ : Fin k, E k)=1 := by simp [E, kp.ne']
  have fv := form k (fun _ => E k); rw [uk] at fv
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at fv
  constructor
  · intro m live g pos total; have mp : (0 : ℝ)<m := by exact_mod_cast live
    let R := ∑ i, (g i - E m) ^ 2
    have rn : 0≤R := sum_nonneg (fun i _ => sq_nonneg _)
    have var : R=(∑ i, (g i) ^ 2) - 1 / m := by
      have v i : (g i - E m) ^ 2=(g i) ^ 2 - 2 * E m * g i + (E m) ^ 2 := by ring
      dsimp [R]; simp_rw [v]; rw [sum_add_distrib, sum_sub_distrib,← mul_sum, total]
      simp [E]; field_simp; ring
    have z := form m g; rw [total] at z
    have price : 2 * (V - pay m g c)=R + ((m : ℝ) - k) * (m - (k + 1)) / (m * k * (k + 1)) := by
      dsimp [V]; rw [var]; dsimp [E, c] at fv z ⊢; field_simp at fv z ⊢; nlinarith only [fv, z]
    have nonneg : 0≤((m : ℝ) - k) * (m - (k + 1)) := by
      rcases le_or_gt m k with l|l
      · have h : (m : ℝ)≤k := by exact_mod_cast l
        apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [h]
      · have h : (k : ℝ) + 1≤m := by exact_mod_cast (show k + 1≤m by omega)
        apply mul_nonneg <;> linarith only [h]
    have den := mul_pos (mul_pos mp kp) (show 0<(k : ℝ) + 1 by positivity)
    have ratio := div_nonneg nonneg den.le
    refine ⟨by linarith only [price, rn, ratio], ?_⟩; constructor
    · intro eq; have rz : R=0 := by linarith only [eq, price, rn, ratio]
      have dz : ((m : ℝ) - k) * (m - (k + 1))=0 := by
        have h : ((m : ℝ) - k) * (m - (k + 1)) / (m * k * (k + 1))=0 := by
          linarith only [eq, price, rz]
        exact (div_eq_zero_iff.mp h).resolve_right den.ne'
      refine ⟨?_, ?_⟩
      · rcases mul_eq_zero.mp dz with a|a <;> have a := sub_eq_zero.mp a
        · left; exact_mod_cast a
        · right; exact_mod_cast a
      · intro i; have h := single_le_sum (s := univ) (f := fun i => (g i - E m) ^ 2)
            (fun j _ => sq_nonneg _) (mem_univ i)
        by_contra ne; nlinarith only [rz, h, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro ⟨size, uniform⟩; have rz : R=0 := by simp [R, uniform]
      rcases size with e|e <;> subst m <;> push_cast at price <;> simp [rz] at price <;> linarith
  · intro i j pi ik pj jk eq
    have e := (div_eq_div_iff kp.ne' (show (k : ℝ) + 1≠0 by positivity)).1 eq
    have cross : i * (k + 1)=j * k := by exact_mod_cast e
    have di : k ∣ i := by
      have h : k ∣ i * k + i := by rw [← Nat.mul_succ, cross]; exact dvd_mul_left _ _
      have q := Nat.dvd_sub h (dvd_mul_left k i)
      simpa using q
    exact (Nat.not_dvd_of_pos_of_lt pi ik) di

end MathlibExt.GameTheory.ApplicationPortfolioGrid
