/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Geometry.Spherical.CohnElkiesAdmissible

/-!
# Euclidean unit-ball volume as the dimension varies

Changing dimension by two gives a rational factor times $\pi$. The two parity subsequences
therefore have geometrically decaying tails, and only two small dimensions need to be compared
for the maximum. The volumes here are the actual Lebesgue measures of Euclidean balls.
-/

public section

open MeasureTheory Metric Filter
open scoped Topology

namespace Real

local notation "V" => (fun n : ℕ ↦ volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- **Unit-ball volume after adding two dimensions.** Write $v_n$ for the Lebesgue volume of
$\{x\in\mathbb R^n:\|x\|_2<1\}$. For every nonnegative integer $n$,
$v_{n+2}=\frac{2\pi}{n+2}v_n$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5C, proof of 5.44,
p. 141, https://measure.axler.net/; the recurrence at $n=0$ is derived here. -/
theorem volume_unitBall_add_two (n : ℕ) : V (n + 2) = (2 * Real.pi / (n + 2)) * V n := by
  simp only [MathlibExt.Geometry.CohnElkies.volume_real_ball_eq_unitBallVolume,
    MathlibExt.Geometry.CohnElkies.unitBallVolume, Nat.cast_add, Nat.cast_ofNat]
  rw [show ((n : ℝ) + 2) / 2 = n / 2 + 1 by ring, Real.rpow_add_one Real.pi_ne_zero,
    Real.Gamma_add_one (s := n / 2 + 1) (by positivity)]
  field_simp

private lemma volume_unitBall_pos (n : ℕ) : 0 < V n := by
  change 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  rw [MathlibExt.Geometry.CohnElkies.volume_real_ball_eq_unitBallVolume,
    MathlibExt.Geometry.CohnElkies.unitBallVolume]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

private lemma volume_unitBall_succ_lt {n : ℕ} (hn : 5 ≤ n) : V (n + 2) < V n := by
  rw [volume_unitBall_add_two]
  apply mul_lt_of_lt_one_left (volume_unitBall_pos _)
  rw [div_lt_one (by positivity)]
  linarith [Real.pi_lt_d2, show (5 : ℝ) ≤ n by exact_mod_cast hn]

private lemma volume_unitBall_lt_succ {n : ℕ} (hn : n ≤ 4) : V n < V (n + 2) := by
  rw [volume_unitBall_add_two]
  apply lt_mul_of_one_lt_left (volume_unitBall_pos _)
  rw [one_lt_div (by positivity)]
  linarith [Real.pi_gt_three, show (n : ℝ) ≤ 4 by exact_mod_cast hn]

/-- **Vanishing volume in high dimensions.** The sequence of Lebesgue volumes of the open
Euclidean unit balls in $\mathbb R^n$ converges to zero as $n\to\infty$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5C, Exercise 12(a),
p. 145, https://measure.axler.net/. -/
theorem tendsto_volume_unitBall_atTop : Tendsto V atTop (𝓝 0) := by
  let M := max (V 16) (V 17)
  have bound (k j : ℕ) (hj : j < 2) : V (16 + 2 * k + j) ≤ M * (1 / 2) ^ k := by
    induction k with
    | zero =>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [M]
    | succ k ih =>
      let m := 16 + 2 * k + j
      rw [show 16 + 2 * (k + 1) + j = m + 2 by dsimp [m]; omega, volume_unitBall_add_two]
      have hm : 16 ≤ m := by dsimp [m]; omega
      have hc : 2 * Real.pi / ((m : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [Real.pi_lt_four, show (16 : ℝ) ≤ m by exact_mod_cast hm]
      calc
        _ ≤ (1 / 2) * V m := mul_le_mul_of_nonneg_right hc (volume_unitBall_pos _).le
        _ ≤ (1 / 2) * (M * (1 / 2) ^ k) := by gcongr
        _ = _ := by ring
  apply (tendsto_add_atTop_iff_nat 16).mp
  apply squeeze_zero (fun i ↦ (volume_unitBall_pos _).le) (g := fun i : ℕ ↦ M * (1 / 2) ^ (i / 2))
  · intro i
    convert bound (i / 2) (i % 2) (Nat.mod_lt i (by decide)) using 2
    omega
  · simpa using (tendsto_const_nhds (x := M)).mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)))

private lemma volume_six_lt_five : V 6 < V 5 := by
  have he : volume (ball (0 : EuclideanSpace ℝ (Fin 6)) 1) =
      ENNReal.ofReal (Real.pi ^ 3 / 6) := by
    simpa [show Nat.factorial 3 = 6 by decide] using
      InnerProductSpace.volume_ball_of_dim_even (k := 3) (E := EuclideanSpace ℝ (Fin 6))
        (by norm_num) 0 1
  have ho : volume (ball (0 : EuclideanSpace ℝ (Fin 5)) 1) =
      ENNReal.ofReal (Real.pi ^ 2 * 8 / 15) := by
    simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using InnerProductSpace.volume_ball_of_dim_odd (k := 2)
      (E := EuclideanSpace ℝ (Fin 5)) (by norm_num) 0 1
  simp only [measureReal_def, he, ho, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 3 / 6),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi ^ 2 * 8 / 15)]
  have hπ : 0 < 16 / 5 - Real.pi := by linarith [Real.pi_lt_d2]
  nlinarith [mul_pos (sq_pos_of_pos Real.pi_pos) hπ]

/-- **Five is the unique dimension of greatest unit-ball volume.** For every nonnegative
integer $n\ne5$, the open Euclidean unit ball of $\mathbb R^n$ has strictly smaller Lebesgue
volume than the open Euclidean unit ball of $\mathbb R^5$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §5C, Exercise 12(b),
p. 145, https://measure.axler.net/; the exercise asks for the maximizing positive dimension,
and the comparison with dimension zero is included here. -/
theorem volume_unitBall_lt_five {n : ℕ} (hn : n ≠ 5) : V n < V 5 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hsmall : n ≤ 6
    · have h4 : V 4 < V 5 := (volume_unitBall_lt_succ (n := 4) (by decide)).trans volume_six_lt_five
      have h2 : V 2 < V 5 := (volume_unitBall_lt_succ (n := 2) (by decide)).trans h4
      have h3 : V 3 < V 5 := volume_unitBall_lt_succ (n := 3) (by decide)
      interval_cases n
      · exact (volume_unitBall_lt_succ (n := 0) (by decide)).trans h2
      · exact (volume_unitBall_lt_succ (n := 1) (by decide)).trans h3
      · exact h2
      · exact h3
      · exact h4
      · exact (hn rfl).elim
      · exact volume_six_lt_five
    · have h : V n < V (n - 2) := by
        convert volume_unitBall_succ_lt (n := n - 2) (by omega) using 2
        omega
      by_cases he : n - 2 = 5
      · exact h.trans_eq (congrArg V he)
      · exact h.trans (ih (n - 2) (by omega) he)

end Real
