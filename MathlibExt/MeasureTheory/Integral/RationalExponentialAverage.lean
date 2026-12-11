/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# An exponential average of a rational function on the positive half-line

The rational factor lies between its tangent at zero and that tangent plus a square.
Integrating this pointwise comparison gives explicit error bounds for every positive rate.
-/

public section

open Set MeasureTheory Real Filter
open scoped Topology

namespace MeasureTheory

local notation "R" => (fun x : ℝ ↦ (x ^ 2 + 1) / (x ^ 2 + x + 1))
local notation "A" => (fun t : ℝ ↦ ∫ x in Ioi (0 : ℝ), t * exp (-(t * x)) * R x)

private lemma rational_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ R x ∧ R x ≤ 1 ∧ 1 - x ≤ R x ∧ R x ≤ 1 - x + x ^ 2 := by
  have hd : 0 < x ^ 2 + x + 1 := by positivity
  refine ⟨by positivity, (div_le_one hd).mpr (by linarith), (le_div_iff₀ hd).mpr ?_,
    (div_le_iff₀ hd).mpr ?_⟩
  · nlinarith [sq_nonneg x, pow_nonneg hx 3]
  · nlinarith [sq_nonneg (x ^ 2)]

private lemma kernel_moment {t : ℝ} (ht : 0 < t) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ t * (x ^ k * exp (-(t * x)))) (Ioi 0) ∧
    (∫ x : ℝ in Ioi 0, t * (x ^ k * exp (-(t * x)))) = (k.factorial : ℝ) / t ^ k := by
  constructor
  · have hs : (-1 : ℝ) < k := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hi := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := 1) hs one_pos ht)
    simpa only [rpow_natCast, rpow_one, neg_mul, IntegrableOn] using hi.const_mul t
  · rw [integral_const_mul]
    have he := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) ht
    simp only [add_sub_cancel_right, Gamma_nat_eq_factorial] at he
    have e : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := (Nat.cast_add_one k).symm
    simp_rw [e, rpow_natCast, div_pow, one_pow, pow_succ t k] at he
    rw [he]
    field_simp [ht.ne']

/-- **Every positive exponential rate gives a quadratic bound for the error.**
For $t>0$, let $A(t)$ be the integral on $(0,\infty)$ of $t e^{-tx}(x^2+1)/(x^2+x+1)$.
The integrand is Lebesgue integrable and $0\le A(t)-(1-1/t)\le 2/t^2$.

Source: derived here. The integer-rate limit is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §7.5, Exercise 7.16, p. 65,
https://bass.math.uconn.edu/. The book does not state these bounds. -/
theorem rational_exponential_average_bounds {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ t * exp (-(t * x)) * R x) (Ioi 0) ∧
      0 ≤ A t - (1 - 1 / t) ∧ A t - (1 - 1 / t) ≤ 2 / t ^ 2 := by
  let K (x : ℝ) := t * exp (-(t * x))
  let M (n : ℕ) (x : ℝ) := t * (x ^ n * exp (-(t * x)))
  have hm (n : ℕ) : IntegrableOn (M n) (Ioi 0) := (kernel_moment ht n).1
  have he (n : ℕ) : (∫ x : ℝ in Ioi 0, M n x) = (n.factorial : ℝ) / t ^ n :=
    (kernel_moment ht n).2
  have hi : IntegrableOn (fun x ↦ K x * R x) (Ioi 0) := by
    refine (hm 0).mono' (by dsimp [K]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨h0, h1, -⟩ := rational_bounds (mem_Ioi.mp hx).le
    have hk : 0 ≤ K x := by dsimp [K]; positivity
    simpa [M, K, Real.norm_of_nonneg (mul_nonneg hk h0)] using mul_le_of_le_one_right hk h1
  have lo := integral_mono_ae ((hm 0).sub (hm 1)) hi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hl := mul_le_mul_of_nonneg_left (rational_bounds (mem_Ioi.mp hx).le).2.2.1
      (show 0 ≤ K x by dsimp [K]; positivity)
    change M 0 x - M 1 x ≤ K x * R x
    convert hl using 1
    dsimp [M, K]
    ring)
  have up := integral_mono_ae hi (((hm 0).sub (hm 1)).add (hm 2)) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hu := mul_le_mul_of_nonneg_left (rational_bounds (mem_Ioi.mp hx).le).2.2.2
      (show 0 ≤ K x by dsimp [K]; positivity)
    change K x * R x ≤ M 0 x - M 1 x + M 2 x
    convert hu using 1
    dsimp [M, K]
    ring)
  have hel : (∫ x in Ioi (0 : ℝ), M 0 x - M 1 x) = 1 - 1 / t := by
    rw [integral_sub (hm 0) (hm 1), he, he]
    norm_num
  have heu : (∫ x in Ioi (0 : ℝ), (M 0 x - M 1 x) + M 2 x) = 1 - 1 / t + 2 / t ^ 2 := by
    rw [integral_add (f := fun x ↦ M 0 x - M 1 x) (g := M 2) ((hm 0).sub (hm 1)) (hm 2), hel, he]
    norm_num
  change (∫ x in Ioi (0 : ℝ), M 0 x - M 1 x) ≤ A t at lo
  change A t ≤ ∫ x in Ioi (0 : ℝ), M 0 x - M 1 x + M 2 x at up
  rw [hel] at lo
  rw [heu] at up
  exact ⟨hi, sub_nonneg.mpr lo, sub_le_iff_le_add.mpr (by rwa [add_comm])⟩

/-- **The rational exponential averages converge to one.**
On the positive half-line, integrate the function $(x^2+1)/(x^2+x+1)$ against the density
$n e^{-nx}$. The resulting sequence converges to one as the positive integer $n$ tends to infinity.

Source: the limit question is posed as an exercise in Richard F. Bass, *Real Analysis for
Graduate Students*, version 5.0, §7.5, Exercise 7.16, p. 65, https://bass.math.uconn.edu/.
The hint headed “Exercise 7.15” on p. 426 treats this integrand: it splits at a positive
cutoff and obtains the limit one. The proof by exponential moments is derived here. -/
theorem tendsto_rational_exponential_average : Tendsto (fun n : ℕ ↦ A n) atTop (𝓝 1) := by
  have hv := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have hw : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hv.pow 2).const_mul 2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ 1 - 1 / (n : ℝ)) (h := fun n : ℕ ↦ 1 - 1 / (n : ℝ) + 2 / (n : ℝ) ^ 2)
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hv
  · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hv).add hw
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact sub_nonneg.mp (rational_exponential_average_bounds (t := n) (by exact_mod_cast hn)).2.1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hb := (rational_exponential_average_bounds (t := n) (by exact_mod_cast hn)).2.2
    linarith

end MeasureTheory
