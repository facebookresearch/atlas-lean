/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficients in Ramanujan's 1103 series

Ramanujan, *Modular equations and approximations to π* (1914), equation (44).
The rising-factorial identity is Lemma 2.15 of Thang Pang Ern and Devandhira Wijaya Wangsa,
*A Proof of Ramanujan's Classic π Formula*, https://arxiv.org/abs/2411.15803v4.
-/

namespace MathlibExt.Analysis.Ramanujan

private lemma factorial_four_succ (n : ℕ) :
    ((4 * (n + 1)).factorial : ℝ) =
      (4 * n + 4 : ℝ) * (4 * n + 3) * (4 * n + 2) * (4 * n + 1) * (4 * n).factorial := by
  rw [show 4 * (n + 1) = 4 * n + 4 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  push_cast
  ring

/-- The three quarter-period rising factorials in Ramanujan's series combine to a single
factorial quotient: `(1/4)ₙ (1/2)ₙ (3/4)ₙ = (4n)! / (256ⁿ n!)`. -/
public theorem quarter_pochhammer_product (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
      (ascPochhammer ℝ n).eval (3 / 4) = (4 * n).factorial / ((256 : ℝ) ^ n * n.factorial) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    simp only [ascPochhammer_succ_eval]
    rw [show ∀ a b c x y z : ℝ, a * x * (b * y) * (c * z) = a * b * c * (x * y * z) by
      intros; ring, ih, factorial_four_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      pow_succ]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- For $n\ge 0$, the unscaled term in Ramanujan's formula (44) is
$t_n=(4n)!(1103+26390n)/((n!)^4\,396^{4n})$. -/
@[expose] public noncomputable def ramanujan1103Term (n : ℕ) : ℝ :=
  (4 * n).factorial * (1103 + 26390 * (n : ℝ)) /
    ((n.factorial : ℝ) ^ 4 * 396 ^ (4 * n))

/-- The unscaled term $t_n$ in Ramanujan's formula (44) has the hypergeometric form

$$
t_n=\frac{(1/4)_n(1/2)_n(3/4)_n}{(n!)^3}\,\frac{1103+26390n}{99^{4n}}.
$$

Here $(a)_n$ is the rising factorial, with $(a)_0=1$. -/
public theorem ramanujan1103Term_eq_pochhammer (n : ℕ) :
    ramanujan1103Term n =
      ((ascPochhammer ℝ n).eval (1 / 4) * (ascPochhammer ℝ n).eval (1 / 2) *
        (ascPochhammer ℝ n).eval (3 / 4)) / (n.factorial : ℝ) ^ 3 *
        (1103 + 26390 * (n : ℝ)) / 99 ^ (4 * n) := by
  rw [quarter_pochhammer_product]
  unfold ramanujan1103Term
  have h : (396 : ℝ) ^ (4 * n) = 256 ^ n * 99 ^ (4 * n) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    norm_num
  rw [h]
  ring

private lemma pochhammer_le_factorial (n : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    (ascPochhammer ℝ n).eval x ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_comm (n + 1 : ℝ)]
    exact mul_le_mul ih (by linarith) (by positivity) (by positivity)

/-- For each $n\ge 0$, the unscaled term $t_n$ of Ramanujan's 1103 series satisfies
$|t_n|\le (1103+26390n)(99^{-4})^n$. -/
public theorem ramanujan1103Term_norm_le (n : ℕ) :
    ‖ramanujan1103Term n‖ ≤ (1103 + 26390 * (n : ℝ)) * ((1 : ℝ) / 99 ^ 4) ^ n := by
  let P (x : ℝ) := (ascPochhammer ℝ n).eval x
  have hp {x : ℝ} (hx : 0 < x) : 0 ≤ P x := (ascPochhammer_pos n x hx).le
  have hP : P (1/4) * P (1/2) * P (3/4) ≤ (n.factorial : ℝ) ^ 3 := by
    rw [pow_succ, sq]
    exact mul_le_mul (mul_le_mul (pochhammer_le_factorial n (by norm_num) (by norm_num))
      (pochhammer_le_factorial n (by norm_num) (by norm_num)) (hp (by norm_num)) (by positivity))
      (pochhammer_le_factorial n (by norm_num) (by norm_num)) (hp (by norm_num)) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold ramanujan1103Term; positivity),
    ramanujan1103Term_eq_pochhammer, div_pow, one_pow, ← pow_mul]
  change P _ * P _ * P _ / _ * _ / _ ≤ _
  have hq := (div_le_one (by positivity : (0 : ℝ) < (n.factorial : ℝ) ^ 3)).mpr hP
  calc _ ≤ 1 * (1103 + 26390 * (n : ℝ)) / 99 ^ (4 * n) := by gcongr
    _ = _ := by ring

/-- The unscaled series with terms $t_n=(4n)!(1103+26390n)/((n!)^4\,396^{4n})$
converges absolutely. This convergence result does not identify the sum. -/
public theorem summable_ramanujan1103Term : Summable ramanujan1103Term := by
  let r : ℝ := 1 / 99 ^ 4
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have h₀ := (summable_geometric_of_norm_lt_one hr).mul_left 1103
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 26390
  refine Summable.of_norm_bounded (h₀.add h₁) fun n => ?_
  simpa [r, add_mul, mul_assoc] using ramanujan1103Term_norm_le n

/-- Let $t_n$ be the unscaled term of Ramanujan's 1103 series and $r=99^{-4}$.
After the first $N$ terms, the unscaled tail satisfies

$$
\left|\sum_{n=N}^{\infty}t_n\right|\le
r^N\left(\frac{1103+26390N}{1-r}+\frac{26390r}{(1-r)^2}\right).
$$

Multiplying this bound by $2\sqrt{2}/9801$ bounds the tail of the scaled series;
no identification of its sum with $1/\pi$ is assumed. -/
public theorem ramanujan1103_tail_bound (N : ℕ) :
    let r : ℝ := 1 / 99 ^ 4
    ‖(∑' n : ℕ, ramanujan1103Term (n + N))‖ ≤
      r ^ N * ((1103 + 26390 * (N : ℝ)) / (1 - r) + 26390 * r / (1 - r) ^ 2) := by
  intro r
  have hr : ‖r‖ < 1 := by norm_num [r, Real.norm_eq_abs]
  have hg := (hasSum_geometric_of_norm_lt_one hr).mul_left (1103 + 26390 * (N : ℝ))
  have hn := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 26390
  have h := (hg.add hn).mul_left (r ^ N)
  have hs := (summable_nat_add_iff N).mpr summable_ramanujan1103Term
  have hbound (n : ℕ) : ‖ramanujan1103Term (n + N)‖ ≤
      r ^ N * ((1103 + 26390 * (N : ℝ)) * r ^ n + 26390 * ((n : ℝ) * r ^ n)) := by
    apply (ramanujan1103Term_norm_le (n + N)).trans_eq
    change _ * r ^ (n + N) = _
    rw [pow_add, Nat.cast_add]
    ring
  have hnorm : Summable (fun n : ℕ => ‖ramanujan1103Term (n + N)‖) := by
    have hn (n : ℕ) : 0 ≤ ramanujan1103Term (n + N) := by unfold ramanujan1103Term; positivity
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hn _)] using hs
  calc _ ≤ ∑' n : ℕ, ‖ramanujan1103Term (n + N)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ _ := (hnorm.tsum_le_tsum hbound h.summable).trans_eq (h.tsum_eq.trans (by ring))

end MathlibExt.Analysis.Ramanujan
