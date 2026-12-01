/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumAlphaBounds

/-!
# Logarithmic bounds for weighted Lucas power sums with positive second parameter

Let $x,y$ be integers with $y > 0$, $|y+1| \le x$, and $D=x^2-4y>0$. For natural $k$ and
positive integers $n,p,q$ satisfying $\sum_{j=1}^k j U_j(x,y)^p = U_n(x,y)^q$, we bound the
sum below by its last term when $k \ge 2$ and above by a geometric sum when $k \ge 3$. Taking
logarithms to base $\alpha = (x+\sqrt{D})/2$ gives the two inequalities. The explicit condition
$D>0$ rules out $x=2$, $y=1$, where $\alpha=1$; allowing $k=0$ adds no inequality.

## References

* Benjamin Earp-Lynch, Simon Earp-Lynch, Omar Kihel and Puntani Pongsumpun, *Extension of the
  Equation ∑ j F_j^p = F_n^q to a Family of Lucas Sequences*, The Fibonacci Quarterly
  62 (2024), no. 3, pp. 241–257, Lemma 2.5. The geometric majorant here uses the pointwise
  terms from Lemma 2.2 (`lucasU_lucasV_alpha_bounds`) rather than the ratios from Lemma 2.3.
* Krisztián Gueth, Florian Luca and László Szalay, *On a Diophantine equation involving powers of
  Fibonacci numbers*, Proceedings of the Japan Academy, Series A, Mathematical Sciences
  96 (2020), no. 4, pp. 33–37, Lemmas 3 and 6 (the Fibonacci estimates generalized in the article).
* The last-summand step follows `weighted_power_sum_log_bounds_of_neg` in
  `MathlibExt.NumberTheory.Recurrences.LucasWeightedPowerSumLogBoundsNeg`.
-/

open scoped BigOperators

namespace MetaMathlibExt

/-- **Logarithmic bounds for weighted Lucas power sums when $y > 0$.** Let $x$ and $y > 0$ be
integers with $|y + 1| \le x$ and $D = x^2 - 4y > 0$, let $(U_m)$ be the Lucas sequence with
parameters $(x, y)$, given by $U_0 = 0$, $U_1 = 1$ and $U_{m+2} = x U_{m+1} - y U_m$, and let
$\alpha = (x + \sqrt{D})/2$. Let $k$ be a natural number and $n$, $p$, $q$ positive integers
with $\sum_{j=1}^k j U_j^p = U_n^q$. If $k \ge 2$, then
$\log_\alpha k + p \log_\alpha x + (k - 2)p < q(n - \log_\alpha \sqrt{D})$. If $k \ge 3$, then
$q \log_\alpha x + (n - 2)q < \log_\alpha k + p(k + 1 - \log_\alpha \sqrt{D}) -
\log_\alpha(\alpha^p - 1)$.

The hypothesis $D > 0$ is added to the statement of the paper: for $x = 2$, $y = 1$ one has
$\alpha = 1$, and $\log_\alpha$ is undefined.

Source: Benjamin Earp-Lynch, Simon Earp-Lynch, Omar Kihel and Puntani Pongsumpun, *Extension of the
Equation ∑ j F_j^p = F_n^q to a Family of Lucas Sequences*, The Fibonacci Quarterly 62 (2024),
no. 3, Lemma 2.5 (`fq-2024-earplynch07182024-lem-2.5`). -/
public theorem weighted_power_sum_log_bounds_of_pos (P : LucasSequenceParams)
    (hypos : 0 < P.q) (hy : |P.q + 1| ≤ P.p) (hD : 0 < P.p ^ 2 - 4 * P.q) {n k p q : ℕ}
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (hsol : ∑ j ∈ Finset.Icc 1 k, (j : ℤ) * lucasU P j ^ p = lucasU P n ^ q) :
    let D : ℝ := P.p ^ 2 - 4 * P.q
    let α : ℝ := (P.p + Real.sqrt D) / 2
    (2 ≤ k → Real.logb α k + p * Real.logb α P.p + ((k : ℝ) - 2) * p <
      q * (n - Real.logb α (Real.sqrt D))) ∧
    (3 ≤ k → q * Real.logb α P.p + ((n : ℝ) - 2) * q <
      Real.logb α k + p * ((k : ℝ) + 1 - Real.logb α (Real.sqrt D)) - Real.logb α (α ^ p - 1)) := by
  intro D α
  let x : ℝ := P.p
  let d := Real.sqrt D
  let U (j : ℕ) : ℝ := lucasU P j
  have hx : 2 ≤ P.p := by
    have := (abs_le.mp hy).2
    omega
  have hx₂ : 2 ≤ x := by
    dsimp only [x]
    exact_mod_cast hx
  have hx₀ : 0 < x := by linarith only [hx₂]
  have hD' : 0 < D := by
    dsimp only [D]
    exact_mod_cast hD
  have hd : 0 < d := Real.sqrt_pos.2 hD'
  have hα : 1 < α := by
    change 1 < (x + d) / 2
    linarith only [hx₂, hd]
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hdα : d < α := by
    have hdx : d < x := by
      have hy' : (0 : ℝ) < P.q := by exact_mod_cast hypos
      have hdsq : d ^ 2 = x ^ 2 - 4 * P.q := Real.sq_sqrt hD'.le
      by_contra! h
      linarith only [hdsq, hy', pow_le_pow_left₀ hx₀.le h 2]
    change d < (x + d) / 2
    linarith only [hdx]
  have hlow {j : ℕ} (hj : 2 ≤ j) : x * α ^ (j - 2) ≤ U j :=
    (lucasU_lucasV_alpha_bounds P (by omega) hy hD hj).1
  have hU₁ : U 1 = 1 := by
    dsimp only [U]
    exact_mod_cast (show lucasU P 1 = 1 by rfl)
  have hupper {j : ℕ} (hj : 1 ≤ j) : U j ≤ α ^ j / d := by
    by_cases hj₁ : j = 1
    · subst j
      rw [hU₁, pow_one]
      exact (le_div_iff₀ hd).2 (by simpa using hdα.le)
    · exact (lucasU_lucasV_alpha_bounds P (by omega) hy hD (n := j) (by omega)).2.2.1 hypos.le
  have hU {j : ℕ} (hj : 1 ≤ j) : 1 ≤ U j := by
    by_cases hj₁ : j = 1
    · rw [hj₁, hU₁]
    · exact (one_le_mul_of_one_le_of_one_le (by linarith only [hx₂])
        (one_le_pow₀ hα.le)).trans (hlow (by omega))
  have hsolR : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * U j ^ p = U n ^ q := by
    dsimp only [U]
    exact_mod_cast hsol
  -- The first term is positive and is distinct from the last term when k ≥ 2.
  have hlast (hk : 2 ≤ k) : (k : ℝ) * U k ^ p < U n ^ q := by
    rw [← hsolR, ← Finset.insert_right_Ico (by omega : 1 ≤ k), Finset.sum_insert (by simp)]
    apply lt_add_of_pos_right
    refine Finset.sum_pos' (fun j hj => ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
    · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans (hU
        (Finset.mem_Ico.mp hj).1)) _)
    · simp [hU₁]
  have hn₂ (hk : 2 ≤ k) : 2 ≤ n := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hterm : (1 : ℝ) ≤ (k : ℝ) * U k ^ p :=
      one_le_mul_of_one_le_of_one_le hk' (one_le_pow₀ (hU (by omega)))
    have hUn : 1 < U n := by
      apply (pow_lt_pow_iff_left₀ zero_le_one (zero_le_one.trans (hU hn)) hq.ne').mp
      simpa only [one_pow] using hterm.trans_lt (hlast hk)
    by_contra! h
    rw [show n = 1 by omega, hU₁] at hUn
    exact (lt_irrefl _) hUn
  constructor
  · intro hk
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hbound : (k : ℝ) * (x * α ^ (k - 2)) ^ p < (α ^ n / d) ^ q := calc
      _ ≤ (k : ℝ) * U k ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hlow hk) p) hk₀.le
      _ < U n ^ q := hlast hk
      _ ≤ (α ^ n / d) ^ q := pow_le_pow_left₀ (zero_le_one.trans (hU hn)) (hupper hn) q
    have hlog := Real.logb_lt_logb hα (by positivity) hbound
    rw [Real.logb_mul hk₀.ne' (by positivity), Real.logb_pow,
      Real.logb_mul hx₀.ne' (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_div (by positivity) hd.ne', Real.logb_pow, Real.logb_self_eq_one hα,
      Nat.cast_sub hk] at hlog
    push_cast at hlog
    linarith only [hlog]
  · intro hk
    have hk₀ : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hn' := hn₂ (by omega)
    let r := α ^ p
    have hr : 1 < r := one_lt_pow₀ hα hp.ne'
    have hr₀ : 0 < r - 1 := sub_pos.mpr hr
    have hgeom : ∑ j ∈ Finset.Icc 1 k, r ^ j < r ^ (k + 1) / (r - 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico hr.ne' (by omega)]
      exact div_lt_div_of_pos_right (sub_lt_self _ (pow_pos (zero_lt_one.trans hr) _)) hr₀
    have hbound : (x * α ^ (n - 2)) ^ q < (k / d ^ p) * (r ^ (k + 1) / (r - 1)) := calc
      _ ≤ U n ^ q := pow_le_pow_left₀ (by positivity) (hlow hn') q
      _ = ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * U j ^ p := hsolR.symm
      _ ≤ ∑ j ∈ Finset.Icc 1 k, (k / d ^ p) * r ^ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hj₁, hjk⟩ := Finset.mem_Icc.mp hj
        calc
          _ ≤ (k : ℝ) * (α ^ j / d) ^ p :=
            mul_le_mul (by exact_mod_cast hjk)
              (pow_le_pow_left₀ (zero_le_one.trans (hU hj₁)) (hupper hj₁) p)
              (pow_nonneg (zero_le_one.trans (hU hj₁)) _) hk₀.le
          _ = _ := by
            rw [div_pow, ← pow_mul, Nat.mul_comm j p, pow_mul, div_mul_eq_mul_div, mul_div_assoc]
      _ = (k / d ^ p) * ∑ j ∈ Finset.Icc 1 k, r ^ j := (Finset.mul_sum ..).symm
      _ < _ := mul_lt_mul_of_pos_left hgeom (by positivity)
    have hlog := Real.logb_lt_logb hα (by positivity) hbound
    rw [Real.logb_pow, Real.logb_mul hx₀.ne' (by positivity), Real.logb_pow,
      Real.logb_mul (by positivity) (by positivity), Real.logb_div hk₀.ne' (by positivity),
      Real.logb_pow, Real.logb_div (by positivity) hr₀.ne', Real.logb_pow] at hlog
    dsimp only [r] at hlog
    rw [Real.logb_pow, Real.logb_self_eq_one hα, Nat.cast_sub hn', Nat.cast_add] at hlog
    norm_num at hlog
    linarith only [hlog]

end MetaMathlibExt
