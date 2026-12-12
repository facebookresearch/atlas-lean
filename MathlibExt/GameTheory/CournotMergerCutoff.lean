/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # An exact merger threshold in homogeneous Cournot competition -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CournotMergerCutoff

/-- **Profit from one firm's chosen quantity.** Inverse demand net of constant unit cost
is $A-BQ$, where $Q$ is total supply and $A,B>0$. With the other firms jointly producing
$y$, a firm producing $x≥0$ receives $x(A-B(x+y))$. Net price is affine on the whole
quantity range, not truncated at zero. There is no fixed cost or output cap.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares a firm's
unilateral payoff changes in the general pure-strategy test. This quantity game is defined here. -/
def profit (A B x y : ℝ) := x * (A - B * (x + y))

/-- **A homogeneous merger benefits its members exactly above a square threshold.** Let
$m≥2$ insiders merge and leave $h≥0$ outsiders independent. All firms choose quantities
simultaneously. With $k$ active firms the symmetric output per firm is $A/[B(k+1)]$;
against the other symmetric quantities, deviating from it loses $B$ times the squared
quantity change. Comparing these equilibria, the merged firm's profit exceeds the sum of
insiders' former profits exactly when $m>(h+1)^2$, and they tie exactly at equality.
Total supply strictly falls, including when the merger is unprofitable to the insiders.
The merger changes no costs and includes no side payment from outsiders.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the pure Nash
criterion. The symmetric quantity and insider profitability comparison are proved here. -/
theorem cutoff (A B : ℝ) (pos : 0 < A) (slope : 0 < B) (h m : ℕ) (several : 2 ≤ m) :
    let q := fun k : ℕ => A / (B * ((k : ℝ) + 1))
    let pi := fun k : ℕ => profit A B (q k) (((k : ℝ) - 1) * q k)
    (∀ k : ℕ, 0 < k → 0 < q k ∧ pi k=A ^ 2 / (B * ((k : ℝ) + 1) ^ 2) ∧
      ∀ x : ℝ, 0 ≤ x → pi k - profit A B x (((k : ℝ) - 1) * q k)=B * (x - q k) ^ 2) ∧
      ((m : ℝ) * pi (h + m) < pi (h + 1) ↔ (h + 1) ^ 2 < m) ∧
      ((m : ℝ) * pi (h + m)=pi (h + 1) ↔ m=(h + 1) ^ 2) ∧
      ((h : ℝ) + 1) * q (h + 1) < ((h : ℝ) + m) * q (h + m) := by
  intro q pi
  have law k : pi k=A ^ 2 / (B * ((k : ℝ) + 1) ^ 2) := by dsimp [pi, profit, q]; field_simp; ring
  refine ⟨fun k _ => ⟨div_pos pos (by positivity), law k, ?_⟩, ?_, ?_, ?_⟩
  · intro x _; dsimp [pi, profit, q]; field_simp; ring
  · rw [law, law]; push_cast
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hp : 0 < A ^ 2 * B * ((m : ℝ) - 1) := by
      have hm : (2 : ℝ) ≤ m := by exact_mod_cast several
      exact mul_pos (mul_pos (sq_pos_of_pos pos) slope) (by linarith)
    constructor
    · intro lt; by_contra! bad; have z : (m : ℝ) ≤ ((h : ℝ) + 1) ^ 2 := by exact_mod_cast bad
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr z)]
    · intro lt; have z : ((h : ℝ) + 1) ^ 2 < m := by exact_mod_cast lt
      nlinarith [mul_pos hp (sub_pos.mpr z)]
  · rw [law, law]; push_cast; rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    have nz : A ^ 2 * B * ((m : ℝ) - 1) ≠ 0 := by
      have hm : (2 : ℝ) ≤ m := by exact_mod_cast several
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ pos.ne') slope.ne') (by linarith)
    constructor
    · intro eq; have z : (A ^ 2 * B * ((m : ℝ) - 1)) * ((m : ℝ) - ((h : ℝ) + 1) ^ 2)=0 := by
        linarith only [eq]
      exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz))
    · intro same; have z : (m : ℝ)=((h : ℝ) + 1) ^ 2 := by exact_mod_cast same
      rw [z]; ring_nf
  · dsimp [q]; push_cast; rw [← mul_div_assoc,← mul_div_assoc]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    have hm : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    nlinarith [mul_pos (mul_pos pos slope) (sub_pos.mpr hm)]

end MathlibExt.GameTheory.CournotMergerCutoff
