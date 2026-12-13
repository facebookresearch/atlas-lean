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

/-! # Interlaced use of an asset by two impatient holders -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ImpatientRightsInterlacing
open Finset

/-- **Discounted value of a finite schedule of uses.** Dates run from one through
$n$, with date zero reserved for normalization. At date $i+1$ a holder receives
fraction $x_i$ in $[0,1]$ and values the full use at the positive date-zero weight
$a_{i+1}$. Values add across dates. The other holder receives the complementary
fraction. Zero dates are allowed, and entries beyond the horizon do not count.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, discusses division
of joint value. The dated shares and their patient or impatient valuation are defined here. -/
def value (n : ℕ) (a x : ℕ → ℝ) := ∑ i ∈ range n, a (i + 1) * x i

/-- **Any nominated dates can be uniquely efficient despite nearly equal patience.**
Fix any finite horizon $n$, any yes-or-no calendar for giving whole uses to the first
holder, and any strictly positive tolerance. Two positive discount schedules can both
start at one, with second-holder one-period factor always one half and first-holder
factor strictly between zero and one and within that tolerance of one half at every
step. The first holder nevertheless values every future use strictly more at date zero.
Give the second holder its nominated complementary schedule's value as a reservation
level. Among all real fractional allocations meeting it, the first holder's value is
maximized exactly by its nominated schedule on the observed dates. All rights can
therefore alternate repeatedly; a single handover is not guaranteed by these bounds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns individual
and joint shares. The realization of a prescribed efficient calendar is proved here. -/
theorem calendar (n : ℕ) (want : ℕ → Bool) (ε : ℝ) (tol : 0 < ε) :
    let s := fun i => if want i then (1 : ℝ) else 0
    ∃ A B : ℕ → ℝ, A 0=1 ∧ B 0=1 ∧ (∀ i, 0<B (i + 1) ∧ B (i + 1)<A (i + 1) ∧
      B (i + 1)=B i / 2 ∧ A (i + 1) / A i ∈ Set.Ioo (0 : ℝ) 1 ∧ |A (i + 1) / A i - 1 / 2|<ε) ∧
      ∀ x : ℕ → ℝ, (∀ i<n, x i ∈ Set.Icc 0 1) →
        value n B (fun i => 1 - s i)≤value n B (fun i => 1 - x i) →
        value n A x≤value n A s ∧ (value n A x=value n A s ↔ ∀ i<n, x i=s i) := by
  intro s; let d := min (ε / 4) (1 / 8); have dp : 0<d := lt_min (by linarith) (by norm_num)
  have de : d≤ε / 4 := min_le_left ..; have dc : d≤1 / 8 := min_le_right ..
  let R : ℕ → ℝ := fun i => if i=0 then 1 else if want (i - 1) then 1 + 2 * d else 1 + d
  let B := fun i : ℕ => (1 / 2 : ℝ) ^ i; let A := fun i => B i * R i
  have bp i : 0<B i := by dsimp [B]; positivity
  have br i : B (i + 1)=B i / 2 := by dsimp [B]; rw [pow_succ]; ring
  have rr i : 1≤R i ∧ R i≤1 + 2 * d := by dsimp [R]; split_ifs <;> constructor <;> linarith
  have next i : R (i + 1)=if want i then 1 + 2 * d else 1 + d := by simp [R]
  have rpos i : 0<R i := by linarith only [(rr i).1]
  refine ⟨A, B, by simp [A, B, R], by simp [B], ?_, ?_⟩
  · intro i; have den : 0<2 * R i := by linarith only [rpos i]
    have rate : A (i + 1) / A i=R (i + 1) / (2 * R i) := by
      dsimp only [A]; rw [br]; field_simp [(bp i).ne', (rpos i).ne']
    have gap : 1<R (i + 1) := by rw [next]; split_ifs <;> linarith only [dp]
    refine ⟨bp _, ?_, br _, ?_, ?_⟩
    · dsimp [A]; nlinarith only [mul_pos (bp (i + 1)) (sub_pos.mpr gap)]
    · rw [rate]; refine ⟨div_pos (rpos _) den, (div_lt_one den).2 ?_⟩
      linarith only [(rr i).1, (rr (i + 1)).2, dc]
    · rw [rate, abs_lt]; have slack := mul_nonneg tol.le (sub_nonneg.mpr (rr i).1)
      constructor
      · suffices h : 1 / 2 - ε<R (i + 1) / (2 * R i) by linarith only [h]
        apply (lt_div_iff₀ den).2; nlinarith only [gap, (rr i).2, de, slack, tol]
      · suffices h : R (i + 1) / (2 * R i)<1 / 2 + ε by linarith only [h]
        apply (div_lt_iff₀ den).2; nlinarith only [(rr (i + 1)).2, (rr i).1, de, slack, tol]
  · intro x box reserve; let p := 1 + 3 * d / 2
    have pp : 0<p := by dsimp [p]; linarith
    let G := fun i => (A (i + 1) - p * B (i + 1)) * (s i - x i)
    have part i (hi : i<n) : 0≤G i ∧ (G i=0 ↔ x i=s i) := by
      have v := box i hi; dsimp [G, A, s]; rw [next]; cases h : want i
      · simp only [Bool.false_eq_true,↓reduceIte]
        have neg : B (i + 1) * (1 + d) - p * B (i + 1)<0 := by
          dsimp [p]; nlinarith only [mul_pos (bp (i + 1)) dp]
        constructor
        · exact mul_nonneg_of_nonpos_of_nonpos neg.le (by linarith only [v.1])
        · rw [mul_eq_zero]; constructor <;> intro z <;>
            first | exact Or.inr (by linarith only [z]) | linarith only [z.resolve_left neg.ne]
      · simp only [↓reduceIte]; have pos : 0<B (i + 1) * (1 + 2 * d) - p * B (i + 1) := by
          dsimp [p]; nlinarith only [mul_pos (bp (i + 1)) dp]
        constructor
        · exact mul_nonneg pos.le (sub_nonneg.mpr v.2)
        · rw [mul_eq_zero]; constructor <;> intro z <;>
            first | exact Or.inr (by linarith only [z]) | linarith only [z.resolve_left pos.ne']
    have wb : value n B x≤value n B s := by
      dsimp [value] at reserve ⊢; simp only [mul_sub, mul_one, sum_sub_distrib] at reserve; linarith
    have id : value n A s - value n A x=p * (value n B s - value n B x)+∑ i ∈ range n, G i := by
      dsimp [value, G]
      rw [mul_sub, mul_sum, mul_sum,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl; intro i _; ring
    have ng := sum_nonneg (s := range n) (fun i hi => (part i (mem_range.mp hi)).1)
    have wg := mul_nonneg pp.le (sub_nonneg.mpr wb)
    refine ⟨by linarith only [id, ng, wg], ?_, ?_⟩
    · intro eq i hi
      have lb := single_le_sum (fun j hj => (part j (mem_range.mp hj)).1) (mem_range.mpr hi)
      exact (part i hi).2.1 (by linarith only [id, eq, wg, lb, (part i hi).1])
    · intro eq; apply sum_congr rfl; intro i hi; rw [eq i (mem_range.mp hi)]

end MathlibExt.GameTheory.ImpatientRightsInterlacing
