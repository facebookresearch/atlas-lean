/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Quality choice under a lifetime replacement obligation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReplacementQualityCharge

/-- **Cost through the first successful delivery.** Each attempt independently succeeds
with probability $q>0$ and costs $c+aq^2$. A failed attempt also incurs handling cost
$h$ and restarts the same job. Expected lifetime cost is $(c+h)/q+aq-h$. The supplier uses
the same quality on every attempt, including replacements.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, evaluates value
of allocations. The constant-quality replacement cost is defined here. -/
def cost (a c h q : ℝ) := (c + h) / q + a * q - h

/-- **Replacement quality and all equivalent per-failure charges.** Assume $a,c>0$,
$h≥0$. The unique lifetime-cost minimizer on $0<q≤1$ is $Q=\min(1,\sqrt{(c+h)/a})$.
If instead just one attempt is financed and failure costs $f≥0$, that attempt may use
any quality in $[0,1]$. It chooses $Q$ exactly at $f=2aQ$ when $c+h<a$, and at all
$f≥2a$ otherwise. The lifetime loss away from $Q$ consists of $a(q-Q)^2/q$ and a boundary
term $(Q-q)(c+h-aQ^2)/(qQ)$ that vanishes in the interior. At $c+h=a$ full reliability
is optimal even though the boundary term is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns surplus.
The renewal cost, single-attempt charge and boundary cases are proved here. -/
theorem quality (a c h : ℝ) (slope : 0 < a) (fixed : 0 < c) (handling : 0 ≤ h) :
    let z := Real.sqrt ((c + h) / a); let Q := min 1 z
    let one := fun f q : ℝ => c + a * q ^ 2 + (1 - q) * f
    Q ∈ Set.Ioc 0 1 ∧ (∀ q ∈ Set.Ioc (0 : ℝ) 1,∀ y : ℝ,
      y=c + a * q ^ 2 + (1 - q) * (h + y) ↔ y=cost a c h q) ∧
      (∀ q ∈ Set.Ioc (0 : ℝ) 1, cost a c h q - cost a c h Q=
        a * (q - Q) ^ 2 / q + (Q - q) * (c + h - a * Q ^ 2) / (q * Q) ∧
        cost a c h Q ≤ cost a c h q ∧
          (cost a c h Q=cost a c h q ↔ q=Q)) ∧
      ∀ f : ℝ, 0 ≤ f → ((∀ q ∈ Set.Icc (0 : ℝ) 1, one f Q ≤ one f q) ↔
        if c + h < a then f=2 * a * Q else 2 * a ≤ f) := by
  intro z Q one
  have n := add_pos_of_pos_of_nonneg fixed handling
  have zp : 0 < z := Real.sqrt_pos.2 (div_pos n slope)
  have zp2 : z ^ 2 * a=c + h := (eq_div_iff slope.ne').1 (Real.sq_sqrt (div_pos n slope).le)
  have qp : 0 < Q := lt_min zero_lt_one zp; have q1 : Q ≤ 1 := min_le_left ..
  have cases : (Q=z ∧ c + h=a * Q ^ 2) ∨ (Q=1 ∧ a ≤ c + h) := by
    by_cases u : z ≤ 1
    · exact Or.inl ⟨min_eq_right u, by rw [show Q=z from min_eq_right u]; linarith only [zp2]⟩
    · refine Or.inr ⟨min_eq_left (by linarith), ?_⟩
      nlinarith only [zp2, mul_nonneg slope.le
        (mul_nonneg (by linarith : 0 ≤ z - 1) (by linarith : 0 ≤ z + 1))]
  refine ⟨⟨qp, q1⟩, ?_, ?_, ?_⟩
  · intro q hq y; dsimp [cost]; field_simp [hq.1.ne']; constructor <;> intro eq <;> linarith
  · intro q hq
    have eq : cost a c h q - cost a c h Q=
        a * (q - Q) ^ 2 / q + (Q - q) * (c + h - a * Q ^ 2) / (q * Q) := by
      dsimp [cost]; field_simp [hq.1.ne', qp.ne']; ring
    have pos : 0 ≤ (Q - q) * (c + h - a * Q ^ 2) / (q * Q) := by
      rcases cases with ⟨_, e⟩|⟨e, v⟩
      · rw [e]; simp
      · rw [e]; simp only [one_pow, mul_one]
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr v)) hq.1.le
    refine ⟨eq, ?_, ?_⟩
    · linarith only [eq, pos, div_nonneg (mul_nonneg slope.le (sq_nonneg (q - Q))) hq.1.le]
    · constructor
      · intro e; by_contra ne; linarith only [eq, e, pos,
          div_pos (mul_pos slope (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) hq.1]
      · rintro rfl; rfl
  · intro f nf; let y := min 1 (f / (2 * a)); have den : 0 < 2 * a := by linarith
    have yn : 0 ≤ y := le_min zero_le_one (div_nonneg nf den.le); have yu : y ≤ 1 := min_le_left ..
    have loss q (qok : q ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (q - y) * (2 * a * y - f) := by
      rcases le_total (f / (2 * a)) 1 with lo|hi
      · have e : y=f / (2 * a) := min_eq_right lo; rw [e]; field_simp [slope.ne']; simp
      · have v := (le_div_iff₀ den).1 hi; rw [show y=1 from min_eq_left hi]
        apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr qok.2); linarith
    have eval q : one f q - one f y=a * (q - y) ^ 2 + (q - y) * (2 * a * y - f) := by
      dsimp [one]; ring
    have minQ : (∀ q ∈ Set.Icc (0 : ℝ) 1, one f Q ≤ one f q) ↔ Q=y := by
      constructor
      · intro best; by_contra ne
        linarith only [best y ⟨yn, yu⟩, eval Q, loss Q ⟨qp.le, q1⟩,
          mul_pos slope (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
      · rintro eq q valid; rw [eq]
        linarith only [eval q, loss q valid, mul_nonneg slope.le (sq_nonneg (q - y))]
    rw [minQ]; split_ifs with cut
    · have lt : z < 1 := by
        by_contra! bad
        nlinarith only [zp2, cut,
          mul_nonneg slope.le (mul_nonneg (sub_nonneg.mpr bad) (show 0 ≤ z + 1 by linarith))]
      have less : Q < 1 := (min_le_right 1 z).trans_lt lt
      constructor
      · intro eq
        have top : f / (2 * a) < 1 := by
          by_contra! bad; rw [show y=1 from min_eq_left bad] at eq; linarith
        rw [show y=f / (2 * a) from min_eq_right top.le] at eq
        linarith only [(eq_div_iff den.ne').1 eq]
      · intro eq; have u : f / (2 * a)=Q := (div_eq_iff den.ne').2 (by linarith only [eq])
        dsimp [y]; rw [u, min_eq_right less.le]
    · have ge : 1 ≤ z := by
        by_contra! bad
        nlinarith only [zp2, cut,
          mul_pos slope (mul_pos (sub_pos.mpr bad) (show 0 < 1 + z by linarith))]
      rw [show Q=1 from min_eq_left ge]; dsimp [y]
      rw [eq_comm, min_eq_left_iff, le_div_iff₀ den, one_mul]

end MathlibExt.GameTheory.ReplacementQualityCharge
