/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Early versus deferred declaration of two claims -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AnnualFilingDeferral

/-- **Net reimbursement under irreversible declaration of the first loss.** Two
independent uniform losses on the unit interval occur in order. Filing pays the
loss; the first filing of the year costs $s≥0$ and any later filing is free. File
the first loss from cutoff $t∈[0,1]$ upward. If it is filed, the later loss has
mean one half. Otherwise the remaining option is to claim just the excess of the
last loss over the fee, when positive. There is no other filing charge.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes independent
randomization. The timing, activation fee and uniform loss model are specified here. -/
def early (s t : ℝ) := (1 - t) * ((1 + t) / 2 - s + 1 / 2) + t * (max 0 (1 - s)) ^ 2 / 2

/-- **The option to defer the first filing is most valuable at a fee of one.**
Take as benchmark the function equal to $1-s+s³/6$ up to a fee of one and to the cube
of the positive part of $2-s$ divided by six thereafter. Read probabilistically, it is
the mean value of filing both claims or neither once both losses are known; the theorem
takes the benchmark as given and does not derive this reading. Against this benchmark, the
best sequential cutoff is $s²/2$ for $s≤1$, then $\min(1,s-1/2)$. The exact
additional value from deferral is positive precisely for $0<s<2$. It peaks
uniquely at fee one, with value $1/24$. From fee $3/2$ the sequential plan pays
nothing, even though bundled claims can still yield strictly positive value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the independent
choice convention. The cutoff and the comparison of filing options are derived here. -/
theorem deferral (s : ℝ) (fee : 0 ≤ s) :
    let I := Set.Icc (0 : ℝ) 1
    let joint := if s≤1 then 1 - s + s ^ 3 / 6 else (max 0 (2 - s)) ^ 3 / 6
    let T := if s≤1 then s ^ 2 / 2 else min 1 (s - 1 / 2)
    let gain := joint - early s T
    T ∈ I ∧ (∀ t ∈ I, early s t≤early s T ∧ (early s t=early s T ↔ t=T)) ∧
      0≤gain ∧ (0<gain ↔ 0<s ∧ s<2) ∧ gain≤1 / 24 ∧ (gain=1 / 24 ↔ s=1) ∧
        (3 / 2≤s → early s T=0) := by
  intro I joint T gain
  have raw : ∀ t ∈ I, early s T - early s t≥(t - T) ^ 2 / 2 := by
    intro t ht; by_cases one : s≤1
    · dsimp [early, T]; rw [ite_eq_left one, max_eq_right (sub_nonneg.mpr one)]; ring_nf; rfl
    · dsimp [early, T]; rw [ite_eq_right one, max_eq_left (sub_nonpos.mpr (le_of_not_ge one))]
      rcases le_total 1 (s - 1 / 2) with l|r
      · rw [min_eq_left l]; nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr l)]
      · rw [min_eq_right r]; ring_nf; rfl
  have feasible : T ∈ I := by
    dsimp [T]; split_ifs with h
    · exact ⟨by positivity, by nlinarith only [mul_self_le_mul_self fee h]⟩
    · exact ⟨le_min (by norm_num) (by linarith), min_le_left ..⟩
  refine ⟨feasible, ?_, ?_⟩
  · intro t ht; have gap := raw t ht; refine ⟨by nlinarith only [gap, sq_nonneg (t - T)], ?_, ?_⟩
    · intro eq; by_contra ne; nlinarith only [eq, gap, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro rfl; rfl
  · by_cases one : s≤1
    · have form : gain=s ^ 3 * (4 - 3 * s) / 24 := by
        dsimp [gain, joint, T, early]
        simp only [one,↓reduceIte, max_eq_right (sub_nonneg.mpr one)]; ring
      have diff : 1 / 24 - gain=(1 - s) ^ 2 * (3 * s ^ 2 + 2 * s + 1) / 24 := by rw [form]; ring
      have c : 0<4 - 3 * s := by linarith
      have cp : 0<3 * s ^ 2 + 2 * s + 1 := by positivity
      refine ⟨by rw [form]; positivity, ?_,
        by nlinarith only [diff, mul_nonneg (sq_nonneg (1 - s)) cp.le], ?_, ?_⟩
      · constructor
        · intro pos; refine ⟨lt_of_le_of_ne fee ?_, by linarith⟩
          intro z; rw [← z] at form; nlinarith
        · rintro ⟨pos, _⟩; rw [form]; positivity
      · constructor
        · intro eq; by_contra ne
          nlinarith only [eq, diff, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne))) cp]
        · intro eq; rw [eq] at form; norm_num at form; exact form
      · intro h; linarith
    · have low := lt_of_not_ge one; have off := sub_nonpos.mpr low.le
      by_cases next : s≤3 / 2
      · have form : gain=(1 - 4 * (s - 1) ^ 3) / 24 := by
          dsimp [gain, joint, T, early]
          simp only [one,↓reduceIte, min_eq_right (show s - 1 / 2≤1 by linarith),
            max_eq_left off, max_eq_right (show 0≤2 - s by linarith)]; ring
        have pos := sub_pos.mpr low
        have cube : (s - 1) ^ 3≤(1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ pos.le (by linarith) 3
        have cp : 0<(s - 1) ^ 3 := pow_pos pos _
        refine ⟨by linarith only [form, cube],⟨fun _ => ⟨by linarith, by linarith⟩,
          fun _ => by linarith only [form, cube]⟩, by linarith only [form, cp],
          iff_of_false ?_ low.ne', ?_⟩
        · intro eq; linarith only [eq, form, cp]
        · intro h; have z := le_antisymm next h
          dsimp [early, T]; rw [ite_eq_right one, z]; norm_num
      · have t : T=1 := by dsimp [T]; rw [ite_eq_right one, min_eq_left (by linarith)]
        have none : early s T=0 := by rw [t]; dsimp [early]; rw [max_eq_left off]; ring
        have form : gain=(max 0 (2 - s)) ^ 3 / 6 := by
          dsimp only [gain, joint]; rw [none, ite_eq_right one]; ring
        have nn := le_max_left (0 : ℝ) (2 - s)
        have lim : max 0 (2 - s)≤1 / 2 := max_le (by norm_num) (by linarith)
        have cube := pow_le_pow_left₀ nn lim 3
        refine ⟨by rw [form]; positivity, ?_, by linarith only [form, cube],
          iff_of_false ?_ low.ne', fun _ => none⟩
        · constructor
          · intro hit; refine ⟨by linarith, ?_⟩; by_contra! no
            rw [max_eq_left (by linarith)] at form; nlinarith
          · rintro ⟨_, ok⟩; rw [form, max_eq_right (sub_nonneg.mpr ok.le)]; positivity
        · intro eq; linarith only [form, cube, eq]

end MathlibExt.GameTheory.AnnualFilingDeferral
