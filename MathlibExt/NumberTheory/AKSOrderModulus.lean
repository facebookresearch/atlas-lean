/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.PrimeCounting.ChebyshevThetaLowerBound
import Mathlib.NumberTheory.Chebyshev
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A small prime modulus of large multiplicative order

Every bad prime divides the input or one of its first $m$ powers minus one. If all primes up
to the cutoff were bad, their product would exceed the product of these exceptional factors.

## References

* V. Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
  §21.2.1, Theorem 21.2, pp. 550–551, <https://shoup.net/ntb/ntb-v2.pdf>.
-/

namespace MathlibExt.NumberTheory

open Finset

/-- **Small prime of large order for AKS.** For $n>1$ and $m\ge1$ there is a prime
$r\nmid n$ below or equal to $6m^2\log n$ such that $n$ has order greater than $m$ modulo $r$.

Source: Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, Version 2,
§21.2.1, Theorem 21.2, pp. 550–551, <https://shoup.net/ntb/ntb-v2.pdf>. The explicit constant
with the natural logarithm is derived here using $\theta(x)>x/3$ for $x\ge3$. -/
public theorem exists_small_prime_large_order {n m : ℕ} (hn : 1 < n) (hm : 0 < m) :
    ∃ r : ℕ, r.Prime ∧ ¬r ∣ n ∧ m < orderOf (n : ZMod r) ∧ (r : ℝ) ≤ 6 * m^2 * Real.log n := by
  classical
  let x := 6 * (m : ℝ)^2 * Real.log n
  let B := n * ∏ i ∈ range m, (n^(i+1) - 1)
  have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hms : 1 ≤ (m : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hm)
  have hx : 3 ≤ x := by
    dsimp [x]; nlinarith [Real.log_two_gt_d9, mul_le_mul_of_nonneg_right hms (Real.log_nonneg
      (show 1 ≤ (n : ℝ) by exact_mod_cast hn.le))]
  have hB : 0 < B := Nat.mul_pos (by omega) (prod_pos (fun i _ ↦ Nat.sub_pos_of_lt
    (one_lt_pow₀ hn (by omega : i+1 ≠ 0))))
  have hupper : B ≤ n^(m*m+1) := by
    dsimp [B]; rw [pow_succ', pow_mul]; apply Nat.mul_le_mul_left
    calc _ ≤ ∏ _i ∈ range m, n^m := prod_le_prod fun i hi ↦
                 (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (mem_range.mp hi))
         _ = _ := by simp
  by_contra! H
  have hd : primorial ⌊x⌋₊ ∣ B := by
    rw [primorial_eq_prod_primesLE]
    apply dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_) (Nat.prod_primeFactors_dvd B)
    intro r hr
    obtain ⟨hrx,hrp⟩ := Nat.mem_primesLE.mp hr
    apply Nat.mem_primeFactors.mpr; refine ⟨hrp, ?_, hB.ne'⟩
    by_cases h : r ∣ n
    · exact dvd_mul_of_dvd_left h _
    · have : Fact r.Prime := ⟨hrp⟩
      have hne : (n : ZMod r) ≠ 0 := fun he ↦ h ((ZMod.natCast_eq_zero_iff _ _).mp he)
      let k := orderOf (n : ZMod r)
      have hk : 0 < k := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one
        (ZMod.pow_card_sub_one_eq_one hne)) (by have := hrp.one_lt; omega)
      have hkm : k ≤ m := by
        by_contra! hh; exact (not_lt_of_ge (Nat.floor_le (by linarith : 0 ≤ x) |>.trans' (by
          exact_mod_cast hrx))) (H r hrp h hh)
      have he : n^k ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by
        push_cast; exact pow_orderOf_eq_one _)
      have hdiv : r ∣ n^k - 1 := he.symm.dvd'
      have hterm := dvd_prod_of_mem (fun i : ℕ ↦ n^(i+1)-1) (mem_range.mpr (by omega : k-1 < m))
      rw [Nat.sub_add_cancel hk] at hterm
      exact dvd_mul_of_dvd_right (hdiv.trans hterm) _
  have hθ := MetaMathlibExt.chebyshev_theta_gt_one_third x hx
  rw [Chebyshev.theta_eq_log_primorial] at hθ
  have hle := (Nat.le_of_dvd hB hd).trans hupper
  have hlog := Real.log_le_log (by exact_mod_cast primorial_pos ⌊x⌋₊) (by
    exact_mod_cast hle : (primorial ⌊x⌋₊ : ℝ) ≤ (n : ℝ)^(m*m+1))
  rw [Real.log_pow] at hlog; push_cast at hlog
  dsimp [x] at hθ
  change Real.log ((primorial ⌊x⌋₊ : ℕ) : ℝ) ≤ _ at hlog
  dsimp only [x] at hlog
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn.le)
  nlinarith [mul_nonneg (sub_nonneg.mpr hms) hlogn]

end MathlibExt.NumberTheory
