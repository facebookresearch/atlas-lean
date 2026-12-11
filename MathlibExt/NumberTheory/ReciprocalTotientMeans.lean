/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.LinearCombination

/-!
# Two upper bounds for reciprocal totients

Expand Euler's product over subsets of the primes dividing each integer. Counting multiples
bounds the average by a convergent Euler product: its logarithm is at most a telescoping
sum. Partial summation then gives the logarithmic bound for the reciprocal totient.

## References

* K. S. Kedlaya, *The Selberg sieve*, MIT Spring 2007, Exercise 8, p. 6,
  <https://kskedlaya.org/18.785/selberg.pdf>, linked from UCSD Math 204C, Spring 2015.
-/

namespace MathlibExt.NumberTheory

open Finset Real Filter Asymptotics
open scoped BigOperators Topology

private noncomputable abbrev w (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹
private noncomputable abbrev A (n : ℕ) := (n:ℝ)/(n.totient:ℝ)
private lemma expand {n : ℕ} (hn : n ≠ 0) : A n = ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, w p := by
  have hφ : (n.totient:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
  rw [← prod_one_add]; apply (div_eq_iff hφ).mpr
  have hh : (n.totient:ℝ) = n * ∏ p ∈ n.primeFactors, (1-(p:ℝ)⁻¹) := by
    simpa using congrArg (Rat.castHom ℝ) (Nat.totient_eq_mul_prod_factors n)
  rw [hh,mul_left_comm,← prod_mul_distrib]
  suffices ∏ p ∈ n.primeFactors, (1+w p)*(1-(p:ℝ)⁻¹) = 1 by rw [this,mul_one]
  apply prod_eq_one; intro p hp
  have H : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  dsimp [w]; field_simp [ne_of_gt (by linarith : 0 < (p:ℝ)),sub_ne_zero.mpr H.ne']; ring

private noncomputable abbrev B (N : ℕ) := ∑ n ∈ Ioc 0 N, A n
private lemma linear_bound (N : ℕ) : B N ≤ Real.exp 1*N := by
  classical
  let P := N.primesLE
  let F (t : Finset ℕ) := ∏ p ∈ t, w p
  let D (t : Finset ℕ) := ∏ p ∈ t, p
  have prime {t : Finset ℕ} (ht : t ∈ P.powerset) {p} (hp : p ∈ t) : p.Prime :=
    (Nat.mem_primesLE.mp (mem_powerset.mp ht hp)).2
  have F0 {t} (ht : t ∈ P.powerset) : 0 ≤ F t := prod_nonneg fun p hp ↦ inv_nonneg.mpr (by
    exact sub_nonneg.mpr (by exact_mod_cast (prime ht hp).one_le))
  have D0 {t} (ht : t ∈ P.powerset) : 0 < D t := prod_pos fun p hp ↦ (prime ht hp).pos
  have inner (n : ℕ) (hn : n ∈ Ioc 0 N) : A n =
      ∑ t ∈ P.powerset, if D t ∣ n then F t else 0 := by
    rw [expand (mem_Ioc.mp hn).1.ne',← sum_filter]; apply sum_congr _ (fun _ _ ↦ rfl)
    ext t; simp only [mem_filter,mem_powerset]; constructor
    · intro h; exact ⟨fun p hp ↦ Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors (h hp)).trans (mem_Ioc.mp hn).2,
        Nat.prime_of_mem_primeFactors (h hp)⟩,
        (Finset.prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd n)⟩
    · intro ⟨h,j⟩ p hp; exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp (h hp)).2,
        (dvd_prod_of_mem id hp).trans j,(mem_Ioc.mp hn).1.ne'⟩
  have hb : B N ≤ (N:ℝ) * ∏ p ∈ P, (1+w p/(p:ℝ)) := by
    unfold B; rw [sum_congr rfl inner,sum_comm,prod_one_add,mul_sum]; apply sum_le_sum; intro t ht
    rw [← sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul,prod_div_distrib,
      ← Nat.cast_prod]
    change (↑(N/D t):ℝ)*F t ≤ N*(F t/(D t:ℝ))
    have le : (↑(N/D t):ℝ) ≤ N/(D t:ℝ) := (le_div_iff₀ (by exact_mod_cast D0 ht)).mpr
      (by exact_mod_cast Nat.div_mul_le_self N (D t))
    calc _ ≤ ((N:ℝ)/D t)*F t := mul_le_mul_of_nonneg_right le (F0 ht)
         _ = _ := by ring
  have tel (n : ℕ) : ∑ j ∈ range n, (1/(j+1:ℝ)-1/(j+2:ℝ)) = 1-1/(n+1:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  have hs : ∑ p ∈ P, w p/(p:ℝ) ≤ 1 := by
    let G (i : ℕ) := 1/((i:ℝ)+1)-1/((i:ℝ)+2)
    have eq : ∑ p ∈ P, w p/(p:ℝ) = ∑ j ∈ P.image (fun p ↦ p-2), G j := by
      rw [sum_image]; · apply sum_congr rfl; intro p hp
                        have hh := (Nat.mem_primesLE.mp hp).2.two_le
                        have hh' : (2:ℝ) ≤ p := by exact_mod_cast hh
                        simp [w,G,Nat.cast_sub hh]; field_simp [show (p:ℝ)-1 ≠ 0 by linarith,
                          show (p:ℝ)-2+1 ≠ 0 by linarith]; ring
      · intro p hp q hq h; have := (Nat.mem_primesLE.mp hp).2.two_le
        have := (Nat.mem_primesLE.mp hq).2.two_le; change p-2=q-2 at h; omega
    rw [eq]; apply le_trans (sum_le_sum_of_subset_of_nonneg (s := P.image (fun p ↦ p-2))
      (t := range (N+1)) (by
        intro j hj; obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (by have := (Nat.mem_primesLE.mp hp).1; omega))
      (fun i _ _ ↦ sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))))
    exact (tel _).le.trans (sub_le_self _ (by positivity))
  apply hb.trans; rw [mul_comm (Real.exp 1)]; gcongr
  calc _ ≤ ∏ p ∈ P, Real.exp (w p/(p:ℝ)) := by
          apply Finset.prod_le_prod₀
          · intro p hp; have hh : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
            exact add_nonneg zero_le_one
              (div_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hh)) (by positivity))
          · intro p _; linarith [Real.add_one_le_exp (w p/(p:ℝ))]
       _ = _ := (Real.exp_sum ..).symm
       _ ≤ _ := Real.exp_le_exp.mpr hs

private noncomputable abbrev H (N : ℕ) := ∑ n ∈ Ioc 0 N, (n.totient:ℝ)⁻¹
private lemma log_bound (N : ℕ) (hN : 0 < N) : H N ≤ Real.exp 1*(1+Real.log N) := by
  let c := Real.exp 1
  have boundRec (n : ℕ) : H n ≤ c*(harmonic n:ℝ) + (B n-c*n)/(n:ℝ) := by
    induction n with
    | zero => simp [H,B]
    | succ n ih =>
      have hi : H (n+1) = H n+((n+1).totient:ℝ)⁻¹ := by
        simp [H,← insert_Ioc_right_eq_Ioc_add_one,add_comm]
      have hj : B (n+1) = B n+(n+1:ℝ)/((n+1).totient:ℝ) := by
        simp [B,A,← insert_Ioc_right_eq_Ioc_add_one,add_comm]
      rw [hi,hj,harmonic_succ]; push_cast
      by_cases hn : n=0; · subst n; simp [H,B,c]
      have Hb := linear_bound n; change B n ≤ c*n at Hb
      have hn' : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have le : (B n-c*n)/(n:ℝ) ≤ (B n-c*n)/(n+1:ℝ) := by
        field_simp; linarith
      calc _ ≤ (c*(harmonic n:ℝ)+(B n-c*n)/(n:ℝ))+((n+1).totient:ℝ)⁻¹ := by linarith
           _ ≤ c*(harmonic n:ℝ)+(B n-c*n)/(n+1:ℝ)+((n+1).totient:ℝ)⁻¹ := by linarith
           _ = _ := by field_simp; ring
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  have hh := boundRec N; have hu := linear_bound N
  calc H N ≤ c*(harmonic N:ℝ) := by
         linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hn.le]
       _ ≤ c*(1+Real.log N) :=
         mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Real.exp_pos _).le

/-- **Two mean bounds for reciprocals of Euler's totient.**
For real $x$ tending to infinity, summing over the positive integers $n\le x$ gives
$\sum n/\varphi(n)=O(x)$ and $\sum 1/\varphi(n)=O(\log x)$.

Source: Posed as an exercise in K. S. Kedlaya, *The Selberg sieve*, MIT Spring 2007,
Exercise 8, p. 6, <https://kskedlaya.org/18.785/selberg.pdf>, linked from UCSD Math 204C,
Spring 2015. The notes give the bounds and a hint; the proof here is derived independently. -/
public theorem reciprocal_totient_means :
    ((fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (n:ℝ)/(n.totient:ℝ)) =O[atTop] (fun x ↦ x)) ∧
    ((fun x : ℝ ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, (n.totient:ℝ)⁻¹) =O[atTop] Real.log) := by
  constructor
  · apply IsBigO.of_bound (Real.exp 1); filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ by positivity),Real.norm_of_nonneg (by linarith)]
    exact (linear_bound _).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (Real.exp_pos _).le)
  · apply IsBigO.of_bound (2*Real.exp 1)
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have hl : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hx)).mpr hx
    have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by norm_num)) hx
    have hn : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx1
    have hlog := Real.log_le_log (by exact_mod_cast hn) (Nat.floor_le (by linarith : 0≤x))
    rw [Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ by positivity),Real.norm_of_nonneg (by linarith)]
    have h := log_bound _ hn
    nlinarith [mul_le_mul_of_nonneg_left hlog (Real.exp_pos 1).le,Real.exp_pos 1,
      mul_le_mul_of_nonneg_left hl (Real.exp_pos 1).le]

end MathlibExt.NumberTheory
