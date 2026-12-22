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

/-! # Choosing when to claim under two possible lifetimes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PensionTimingLottery
open Finset

/-- **Pension receipts relative to the best date for a known lifetime.** Claiming at
nonnegative date $t$ sets the annual benefit rate equal to $t$. It is collected for
the time left before death at $L>0$, or not at all if death comes first. Normalize by
the benchmark $L^2/4$, the receipts from claiming at $L/2$ with that lifetime known.
A lottery is chosen before the lifetime is known and cannot depend on it.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares returns from
available actions. The accrual rule and the lifetime benchmark are specified here. -/
def receipts (L t : ℝ) := 4 * t * max 0 (L - t) / L ^ 2

/-- **The optimal worst-lifetime guarantee needs two different claiming dates.**
Suppose the possible lifetimes are one and $b>3$. A finite lottery assigns nonnegative
probabilities totaling one to dates in $[0,b]$. Assess it at the smaller of its two
expected normalized receipts. The best guarantee is $e=b/(2(b-1))$. Every attaining
lottery uses only dates $e$ and $b/2$ at positive probability and gives date $e$
probability $(b-1)/(2(b-2))$. Both probabilities are strictly positive. Conversely
the two-date lottery with those weights attains the bound at both lifetimes; thus no
fixed date suffices. States of probability zero impose no support restrictions.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares payoffs.
The binding lifetimes and the necessity of randomized claiming are derived here. -/
theorem guarantee (b : ℝ) (long : 3 < b) :
    let e := b / (2 * (b - 1)); let h := b / 2; let w := (b - 1) / (2 * (b - 2))
    0<w ∧ w<1 ∧ e<h ∧ (∀ {I : Type} [Fintype I] (p t : I → ℝ),
      (∀ i, 0≤p i ∧ t i ∈ Set.Icc 0 b) → (∑ i, p i)=1 →
      let A := ∑ i, p i * receipts 1 (t i); let B := ∑ i, p i * receipts b (t i)
      min A B≤e ∧ (min A B=e → (∀ i, 0<p i → t i=e ∨ t i=h) ∧
        (∑ i, if t i=e then p i else 0)=w)) ∧
      ∀ L ∈ ({1, b} : Finset ℝ), w * receipts L e + (1 - w) * receipts L h=e := by
  classical
  intro e h w; let k := (b - 2) / b
  have bp : 0<b := by linarith
  have d : 0<b - 1 := by linarith
  have d' : 0<b - 2 := by linarith
  have wp : 0<w := div_pos d (by positivity)
  have wl : w<1 := (div_lt_one (by linarith : 0<2 * (b - 2))).2 (by linarith)
  have e0 : 0<e := div_pos bp (by positivity)
  have e1 : e<1 := (div_lt_one (by linarith : 0<2 * (b - 1))).2 (by linarith)
  have h1 : 1<h := by dsimp [h]; linarith
  have kp : 0<k := div_pos d' bp
  have id : k * e + e=1 := by dsimp [k, e]; field_simp; ring
  have cert t (box : t ∈ Set.Icc (0 : ℝ) b) :
      k * receipts 1 t + receipts b t≤1 ∧ (k * receipts 1 t + receipts b t=1 ↔ t=e ∨ t=h) := by
    by_cases small : t≤1
    · have eq : 1 - (k * receipts 1 t + receipts b t)=((2 * (b - 1) * t - b) / b) ^ 2 := by
        dsimp [receipts, k]
        rw [max_eq_right (sub_nonneg.mpr small),
          max_eq_right (sub_nonneg.mpr box.2)]
        field_simp; ring
      have nn := sq_nonneg ((2 * (b - 1) * t - b) / b); refine ⟨by linarith only [eq, nn], ?_⟩
      constructor
      · intro z; left; apply (eq_div_iff (by positivity : 2 * (b - 1)≠0)).2
        have zz : (2 * (b - 1) * t - b) / b=0 := by nlinarith only [eq, z]
        have a := (div_eq_zero_iff.mp zz).resolve_right bp.ne'; linarith only [a]
      · rintro (rfl|rfl)
        · have z : (2 * (b - 1) * e - b) / b=0 := by dsimp [e]; field_simp; ring
          rw [z] at eq; linarith only [eq]
        · linarith only [small, h1]
    · have eq : 1 - (k * receipts 1 t + receipts b t)=((2 * t - b) / b) ^ 2 := by
        dsimp [receipts]
        rw [max_eq_left (by linarith : 1 - t≤0), max_eq_right (sub_nonneg.mpr box.2)]
        field_simp; ring
      refine ⟨by nlinarith only [eq, sq_nonneg ((2 * t - b) / b)], ?_⟩; constructor
      · intro z; right; have zz : (2 * t - b) / b=0 := by nlinarith only [eq, z]
        have a := (div_eq_zero_iff.mp zz).resolve_right bp.ne'; dsimp [h]; linarith only [a]
      · rintro (rfl|rfl)
        · linarith only [small, e1]
        · dsimp [h] at eq; have v : (2 * (b / 2) - b) / b=0 := by ring
          rw [v] at eq; linarith only [eq]
  have early : w * receipts 1 e=e := by
    dsimp [receipts]; rw [max_eq_right (sub_nonneg.mpr e1.le)]; dsimp [w, e]; field_simp; ring
  have none : receipts 1 h=0 := by simp [receipts, max_eq_left (sub_nonpos.mpr h1.le)]
  refine ⟨wp, wl, e1.trans h1, ?_, ?_⟩
  · intro I _ p t legal total A B
    have bound i := (cert (t i) (legal i).2).1
    let slack := fun i => p i * (1 - (k * receipts 1 (t i) + receipts b (t i)))
    have pos i : 0≤slack i := mul_nonneg (legal i).1 (sub_nonneg.mpr (bound i))
    have sum : (∑ i, slack i)=1 - (k * A + B) := by
      dsimp [slack, A, B]; simp_rw [mul_sub, mul_add, mul_one]
      rw [sum_sub_distrib, sum_add_distrib, total, mul_sum]
      congr 2; apply sum_congr rfl; intro i _; ring
    have ub := sum_nonneg (s := univ) (fun i _ => pos i)
    refine ⟨?_, ?_⟩
    · by_contra! no; have z := lt_min_iff.mp no
      nlinarith only [id, ub, sum, z.2, mul_pos kp (sub_pos.mpr z.1)]
    · intro mx; have am : e≤A := mx ▸ min_le_left ..; have bm : e≤B := mx ▸ min_le_right ..
      have a : A=e := by by_contra ne; have g := lt_of_le_of_ne am (Ne.symm ne)
                         nlinarith only [id, ub, sum, bm, mul_pos kp (sub_pos.mpr g)]
      have ss : (∑ i, slack i)=0 := by rw [a] at sum; linarith only [id, ub, sum, bm]
      have support i (pp : 0<p i) : t i=e ∨ t i=h := by
        have v := single_le_sum (s := univ) (fun j _ => pos j) (mem_univ i)
        have si : slack i=0 := by linarith only [ss, pos i, v]
        apply (cert _ (legal i).2).2.1; have z := (mul_eq_zero.mp si).resolve_left pp.ne'; linarith
      refine ⟨support, ?_⟩
      have term i : p i * receipts 1 (t i)=(if t i=e then p i else 0) * receipts 1 e := by
        by_cases z : p i=0
        · simp [z]
        · rcases support i (lt_of_le_of_ne (legal i).1 (Ne.symm z)) with q|q
          · simp [q]
          · simp [q, none, (e1.trans h1).ne']
      dsimp [A] at a; rw [sum_congr rfl (fun i _ => term i),← sum_mul] at a
      apply mul_right_cancel₀ (b := receipts 1 e) _ (a.trans early.symm)
      intro z; rw [z, mul_zero] at early; linarith only [early, e0]
  · intro L mem; simp only [mem_insert, mem_singleton] at mem; rcases mem with rfl|rfl
    · rw [none, early]; ring
    · have a := (cert e ⟨e0.le, e1.le.trans (by linarith)⟩).2.2 (Or.inl rfl)
      have z := (cert h ⟨by dsimp [h]; linarith, by dsimp [h]; linarith⟩).2.2 (Or.inr rfl)
      rw [none, mul_zero, zero_add] at z; rw [z]; linear_combination w * a - k * early - id

end MathlibExt.GameTheory.PensionTimingLottery
