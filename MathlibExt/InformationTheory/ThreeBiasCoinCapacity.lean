/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace InformationTheory
open Real

private lemma entropy_support_line {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    0 ≤ u - x - x * log u - negMulLog x ∧
    (u - x - x * log u - negMulLog x = 0 ↔ x = u) := by
  rcases hx.eq_or_lt with e|h
  · subst x; simp [hu.le,hu.ne',hu.ne]
  have id : u - x - x*log u - negMulLog x = x*((u/x-1)-log (u/x)) := by
    rw [log_div hu.ne' h.ne',negMulLog]; field_simp; ring
  rw [id]; have pos := div_pos hu h
  refine ⟨mul_nonneg h.le (sub_nonneg.mpr (log_le_sub_one_of_pos pos)),⟨?_,?_⟩⟩
  · intro eq; by_contra ne
    have n : u/x ≠ 1 := fun e => ne ((div_eq_one_iff_eq h.ne').mp e).symm
    exact (mul_pos h (sub_pos.mpr (log_lt_sub_one_of_pos pos n))).ne' eq
  · rintro rfl; simp [h.ne']

/-- **Two tosses with bias zero, one half, or one have capacity log(17/8).**
The sender chooses one of three biases and the receiver observes both independent tosses.
For prior masses $x,y,z$ on the always-zero, always-one and fair inputs, respectively,
the four output masses are $x+z/4,y+z/4,z/4,z/4$. Subtracting the mean row entropy from
output entropy gives the information in nats. Its unique maximizing prior assigns $2/17$
to the fair coin and $15/34$ to each deterministic coin. Boundary priors are included.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.24, p. 179, studies asymptotic capacity when any Bernoulli bias
can be used. The exact two-toss calculation here restricts the input to three specified biases.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem three_bias_coin_capacity :
    let I := fun x y z : ℝ => negMulLog (x + z/4) + negMulLog (y + z/4) +
      2 * negMulLog (z/4) - z * log 4
    I (15/34) (15/34) (2/17) = log (17/8) ∧ ∀ x y z : ℝ,
      0 ≤ x → 0 ≤ y → 0 ≤ z → x+y+z = 1 → I x y z ≤ log (17/8) ∧
        (I x y z = log (17/8) ↔ x = 15/34 ∧ y = 15/34 ∧ z = 2/17) := by
  intro I
  let A : ℝ := 8/17; let B : ℝ := 1/34
  let gap := fun t u => u-t-t*log u-negMulLog t
  have hA : log A = 3*log 2-log 17 := by
    dsimp [A]; rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow]; ring
  have hB : log B = -(log 2+log 17) := by
    dsimp [B]; rw [one_div,log_inv,show (34:ℝ)=2*17 by norm_num,log_mul (by norm_num) (by norm_num)]
  have hC : log (17/8) = log 17-3*log 2 := by
    rw [log_div (by norm_num) (by norm_num),show (8:ℝ)=2^3 by norm_num,log_pow]; ring
  have dual x y z (h : x+y+z=1) : log (17/8)-I x y z =
      gap (x+z/4) A + gap (y+z/4) A + 2*gap (z/4) B := by
    dsimp only [gap,I]; rw [hA,hB,hC,show (4:ℝ)=2^2 by norm_num,log_pow]
    dsimp only [A,B]; linear_combination (1 - log 17 + 3*log 2) * h
  have opt : I (15/34) (15/34) (2/17) = log (17/8) := by
    have e := dual (15/34) (15/34) (2/17) (by norm_num)
    norm_num only [show (15/34:ℝ)+(2/17)/4=A by norm_num [A],
      show (2/17:ℝ)/4=B by norm_num [B]] at e
    have za : gap A A = 0 := (entropy_support_line (by norm_num [A]) (by norm_num [A])).2.mpr rfl
    have zb : gap B B = 0 := (entropy_support_line (by norm_num [B]) (by norm_num [B])).2.mpr rfl
    linarith only [e,za,zb]
  refine ⟨opt,?_⟩; intro x y z hx hy hz hn
  have a := entropy_support_line (x := x+z/4) (u := A) (by positivity) (by norm_num [A])
  have b := entropy_support_line (x := y+z/4) (u := A) (by positivity) (by norm_num [A])
  have c := entropy_support_line (x := z/4) (u := B) (by positivity) (by norm_num [B])
  have e := dual x y z hn; dsimp only [gap] at e; refine ⟨by linarith [a.1,b.1,c.1],⟨?_,?_⟩⟩
  · intro h; have h₁ := a.2.mp (by linarith [a.1,b.1,c.1])
    have h₂ := b.2.mp (by linarith [a.1,b.1,c.1])
    have h₃ := c.2.mp (by linarith [a.1,b.1,c.1]); dsimp only [A,B] at h₁ h₂ h₃
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩; exact opt

end InformationTheory
