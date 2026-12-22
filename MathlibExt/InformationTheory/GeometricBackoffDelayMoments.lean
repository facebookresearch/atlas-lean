/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace InformationTheory

/-- **Mean and variance thresholds for geometrically increasing retry delays.**
Each attempt fails independently with chance $q<1$. The first attempt costs one time unit;
after each failure the next cost is multiplied by $b>1$. The expected total cost is finite
exactly when $bq<1$, and then equals $1/(1-bq)$. The second moment is finite precisely
when $b^2q<1$. In this smaller region the variance is
$b^2q(1-q)/((1-bq)^2(1-b^2q))$. Thus finite mean need not imply finite jitter, including
at the second-moment boundary.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.4, p. 175 (geometric law for a positive trial count).
Proved here: both delay-moment cutoffs and the exact variance of multiplicative backoff.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem geometric_backoff_delay_moments (b q : ℝ) (hb : 1 < b) (hq : q ∈ Set.Ico 0 1) :
    let w := fun n : ℕ => (1-q)*q^n
    let D := fun n : ℕ => (b^(n+1)-1)/(b-1)
    let μ := 1/(1-b*q)
    (Summable (fun n => w n*D n) ↔ b*q<1) ∧ (b*q<1 → HasSum (fun n => w n*D n) μ) ∧
      (Summable (fun n => w n*(D n)^2) ↔ b^2*q<1) ∧
      (b^2*q<1 → HasSum (fun n => w n*(D n-μ)^2)
        (b^2*q*(1-q)/((1-b*q)^2*(1-b^2*q)))) := by
  intro w D μ
  have bp : 0<b := by linarith
  have bn := sub_pos.mpr hb; have qp := sub_pos.mpr hq.2
  have base n : b^n≤D n := by
    dsimp only [D]; rw [le_div_iff₀ bn,pow_succ]; linarith only [one_le_pow₀ hb.le (n:=n)]
  have law := (hasSum_geometric_of_lt_one hq.1 hq.2).mul_left (1-q)
  have total : HasSum w 1 := by convert law using 1; field_simp [qp.ne']
  have mom (j : ℕ) (ok : b^j*q<1) : HasSum (fun n => w n*(b^n)^j) ((1-q)/(1-b^j*q)) := by
    have gs := (hasSum_geometric_of_lt_one (mul_nonneg (pow_pos bp j).le hq.1) ok).mul_left (1-q)
    convert gs using 1
    · funext n; dsimp only [w]; rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n j]; ring
    · ring
  have nec (j : ℕ) (h : Summable fun n => w n*(D n)^j) : b^j*q<1 := by
    have wn n : 0≤w n := mul_nonneg qp.le (pow_nonneg hq.1 _)
    have bound n : (1-q)*(b^j*q)^n≤w n*(D n)^j := by
      have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos bp n).le (base n) j) (wn n)
      convert l using 1; rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm j n]; dsimp [w]; ring
    have sm : Summable (fun n : ℕ => (1-q)*(b^j*q)^n) := h.of_nonneg_of_le
      (fun n => mul_nonneg qp.le (pow_nonneg (mul_nonneg (pow_pos bp j).le hq.1) _)) bound
    have geom : Summable (fun n : ℕ => (b^j*q)^n) := (summable_mul_left_iff qp.ne').mp sm
    have z := summable_geometric_iff_norm_lt_one.mp geom
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_pos bp j).le hq.1)] using z
  have mean (h : b*q<1) : HasSum (fun n => w n*D n) μ := by
    have m := (mom 1 (by simpa using h)).mul_left b
    convert (m.sub total).div_const (b-1) using 1
    · funext n; dsimp only [D]; rw [pow_succ,pow_one]; ring
    · dsimp only [μ]; rw [pow_one]; field_simp [(sub_pos.mpr h).ne',bn.ne']; ring
  have lower (h : b^2*q<1) : b*q<1 := by
    exact (mul_le_mul_of_nonneg_right (by nlinarith only [mul_pos bp bn] : b≤b^2) hq.1).trans_lt h
  have sec (h : b^2*q<1) : HasSum (fun n => w n*(D n)^2)
      ((1+b*q)/((1-b*q)*(1-b^2*q))) := by
    have m2 := (mom 2 h).mul_left (b^2)
    have m1 := (mom 1 (by simpa using lower h)).mul_left (2*b)
    convert ((m2.sub m1).add total).div_const ((b-1)^2) using 1
    · funext n; dsimp only [D]; rw [pow_succ]; field_simp [bn.ne']; ring
    · rw [pow_one]; field_simp [(sub_pos.mpr h).ne',(sub_pos.mpr (lower h)).ne',bn.ne']; ring
  refine ⟨⟨fun h => by simpa using nec 1 (by simpa using h),fun h => (mean h).summable⟩,
    mean,⟨nec 2,fun h => (sec h).summable⟩,?_⟩
  intro h
  convert (((sec h).sub ((mean (lower h)).mul_left (2*μ))).add (total.mul_left (μ^2))) using 1
  · funext n; ring
  · dsimp only [μ]; field_simp [(sub_pos.mpr (lower h)).ne',(sub_pos.mpr h).ne']; ring

end InformationTheory
