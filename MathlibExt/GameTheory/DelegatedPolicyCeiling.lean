/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # How much discretion to give a biased delegate -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DelegatedPolicyCeiling
open MeasureTheory

/-- **Ex ante cost of an upper limit on discretion.** A public policy target $s$ is
uniform on $[0,1]$. The delegate's ideal is $s+b$ with upward bias $b>0$. Under an
upper limit $C$ it chooses the smaller of its ideal and the limit. The principal pays
the squared distance from $s$. Neither participant has hidden information when policy
is chosen; the limit is fixed before the common state is realized.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
payoffs. The uniform-state delegation loss is defined here. -/
def loss (b C : ℝ) := ∫ s in (0 : ℝ)..1, (min (s + b) C - s) ^ 2

/-- **Optimal delegation ceiling with a uniform public target.** For $b>0$ restrict the
ceiling to $[0,1+b]$, the relevant range of nonnegative limits. The unique optimal
ceiling is $1-b$ when $b≤1/2$, and $1/2$ otherwise. For small bias the minimum mean
squared loss is $b^2-4b^3/3$; for large bias it is $1/12$, the loss of always choosing
the midpoint. Below $b$ the delegate always chooses the ceiling. Above $b$ it chooses
its ideal up to state $C-b$ and then chooses the ceiling. The two cases agree at $b=1/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, describes individual
best responses. The optimal upper limit and its welfare cost are proved here. -/
theorem ceiling (b : ℝ) (bias : 0 < b) :
    let C := if b ≤ 1 / 2 then 1 - b else 1 / 2
    C ∈ Set.Icc 0 (1 + b) ∧ loss b C=(if b ≤ 1 / 2 then b ^ 2 - 4 * b ^ 3 / 3 else 1 / 12) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (1 + b), loss b C ≤ loss b x ∧ (loss b x=loss b C ↔ x=C) := by
  intro C
  let L := fun x : ℝ => (x - 1 / 2) ^ 2 + 1 / 12
  let U := fun x : ℝ => (x - b) * b ^ 2 + ((1 - x) ^ 3 + b ^ 3) / 3
  have integ x y C : (∫ s in x..y, (C - s) ^ 2)=((y - C) ^ 3 - (x - C) ^ 3) / 3 := by
    have same s : (C - s) ^ 2=(s - C) ^ 2 := by ring
    simp_rw [same]
    rw [intervalIntegral.integral_comp_sub_right (fun s : ℝ => s ^ 2) C, integral_pow]
    norm_num
  have left x (le : x ≤ b) : loss b x=L x := by
    dsimp [loss, L]
    rw [intervalIntegral.integral_congr (g := fun s => (x - s) ^ 2) ?_, integ]
    · ring
    intro s hs; rw [Set.uIcc_of_le (by norm_num)] at hs
    change (min (s + b) x - s) ^ 2=(x - s) ^ 2; rw [min_eq_right (by linarith [hs.1])]
  have right x (bx : b ≤ x) (upper : x ≤ 1 + b) : loss b x=U x := by
    have lo := sub_nonneg.mpr bx; have hi : x - b ≤ 1 := by linarith
    let f := fun s : ℝ => (min (s + b) x - s) ^ 2
    have con : Continuous f := by dsimp [f]; fun_prop
    change (∫ s in (0 : ℝ)..1, f s)=_; rw [← intervalIntegral.integral_add_adjacent_intervals
      (con.intervalIntegrable 0 (x - b)) (con.intervalIntegrable (x - b) 1)]
    rw [intervalIntegral.integral_congr (g := fun _ => b ^ 2) ?_, intervalIntegral.integral_const,
      intervalIntegral.integral_congr (g := fun s => (x - s) ^ 2) ?_, integ]
    · dsimp [U]; ring
    · intro s hs; rw [Set.uIcc_of_le hi] at hs; dsimp [f]; rw [min_eq_right (by linarith [hs.1])]
    · intro s hs; rw [Set.uIcc_of_le lo] at hs; dsimp [f]
      rw [min_eq_left (by linarith [hs.2])]; ring
  have join : L b=U b := by dsimp [L, U]; ring
  have small x : U x - U (1 - b)=(x - (1 - b)) ^ 2 * (1 + 2 * b - x) / 3 := by dsimp [U]; ring
  have large x :
      U x - U b=(2 * b - 1) * (x - b) * (1 - (x - b) / 2)
        +(x - b) ^ 2 * (1 / 2 - (x - b) / 3) := by
    dsimp [U]; ring
  by_cases cut : b ≤ 1 / 2
  · simp only [C, ite_eq_left cut]; have mid := right (1 - b) (by linarith) (by linarith)
    refine ⟨⟨by linarith, by linarith⟩, by rw [mid]; dsimp [U]; ring, ?_⟩; intro x ok
    by_cases eq : x=1 - b
    · simp [eq]
    · have gt : loss b (1 - b) < loss b x := by
        rw [mid]; rcases le_or_gt b x with up|dn
        · rw [right x up ok.2]
          linarith only [small x, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr eq))
            (show 0 < 1 + 2 * b - x by linarith [ok.2])]
        · rw [left x dn.le]; have u : U (1 - b) ≤ U b := by
            linarith only [small b, mul_nonneg (sq_nonneg (b - (1 - b)))
              (by linarith : 0 ≤ 1 + 2 * b - b)]
          rw [← join] at u; apply lt_of_le_of_lt u; dsimp [L]
          nlinarith only [mul_pos (sub_pos.mpr dn) (show 0 < 1 - x - b by linarith)]
      exact ⟨gt.le, iff_of_false gt.ne' eq⟩
  · simp only [C, ite_eq_right cut]; have mid := left (1 / 2) (by linarith)
    refine ⟨⟨by norm_num, by linarith⟩, by rw [mid]; dsimp [L]; ring, ?_⟩; intro x ok
    by_cases eq : x=1 / 2
    · simp [eq]
    · have gt : loss b (1 / 2) < loss b x := by
        rw [mid]; rcases le_or_gt x b with dn|up
        · rw [left x dn]; dsimp [L]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr eq)]
        · rw [right x up.le ok.2]; have z := large x
          have p := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * b - 1) (sub_nonneg.mpr up.le))
            (by linarith [ok.2] : 0 ≤ 1 - (x - b) / 2)
          have q := mul_nonneg (sq_nonneg (x - b)) (by linarith [ok.2] : 0 ≤ 1 / 2 - (x - b) / 3)
          rw [← join] at z; dsimp [L] at z ⊢
          nlinarith only [p, q, z, sq_pos_of_ne_zero (show b - 1 / 2 ≠ 0 by linarith)]
      exact ⟨gt.le, iff_of_false gt.ne' eq⟩

end MathlibExt.GameTheory.DelegatedPolicyCeiling
