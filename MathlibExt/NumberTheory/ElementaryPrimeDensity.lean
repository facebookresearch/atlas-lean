/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A finite factorial sieve for the density of primes

## References

* N. Elkies, [*Elementary approaches I: Variations on a theme of Euclid*](https://people.math.harvard.edu/~elkies/M229.22/elem.pdf),
  Math 229 notes, Exercises 6–7, p. 4.
-/

namespace MetaMathlibExt

open Finset Filter
open scoped Topology

private lemma totient_blocks (a b : ℕ) (hb : 0 < b) : (a*b).totient ≤ a*b.totient := by
  let T := (range b).filter b.Coprime
  let f (n : ℕ) := (n/b,n%b)
  have H : Set.MapsTo f (↑((range (a*b)).filter (a*b).Coprime)) (↑(range a ×ˢ T)) := by
    intro n hn
    obtain ⟨hi,hc⟩ := mem_filter.mp hn
    refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr (mem_range.mp hi)),?_⟩
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb),?_⟩
    have h := (Nat.coprime_mul_iff_left.mp hc).2
    rwa [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,← Nat.gcd_rec]
  have h := card_le_card_of_injOn f H (by
    intro i _ j _ hij
    have h₁ := congrArg Prod.fst hij; have h₂ := congrArg Prod.snd hij
    change i/b=j/b at h₁; change i%b=j%b at h₂
    rw [← Nat.mod_add_div i b,← Nat.mod_add_div j b,h₁,h₂])
  simpa only [f,card_product,card_range,Nat.totient_eq_card_coprime,T] using h

/-- **Harmonic bound for the totient of a factorial.** For every $t\ge0$, the harmonic number
$H_t$ and Euler’s totient satisfy $H_t\,\varphi(t!)\le t!$.

Source: N. Elkies, [*Elementary approaches I: Variations on a theme of Euclid*](https://people.math.harvard.edu/~elkies/M229.22/elem.pdf),
Exercises 6–7, p. 4, on residue classes and the totient; the factorial bound is derived here. -/
public theorem harmonic_mul_totient_factorial_le (t : ℕ) :
    harmonic t * t.factorial.totient ≤ (t.factorial : ℚ) := by
  let A := t.factorial
  have hA : 0 < A := Nat.factorial_pos _
  have sub : Icc 1 t ⊆ A.divisors := by
    intro i hi; obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_factorial h₁ h₂,hA.ne'⟩
  rw [harmonic_eq_sum_Icc, sum_mul]
  calc
    _ ≤ ∑ i ∈ Icc 1 t, ((A/i).totient : ℚ) := by
      apply sum_le_sum; intro i hi
      have hi₀ := (mem_Icc.mp hi).1
      have hd := Nat.dvd_of_mem_divisors (sub hi)
      have hp : 0 < A/i := Nat.div_pos (Nat.le_of_dvd hA hd) hi₀
      have he := totient_blocks i (A/i) hp
      rw [Nat.mul_div_cancel' hd] at he
      rw [← div_eq_inv_mul,div_le_iff₀ (by positivity)]
      exact_mod_cast (he.trans_eq (mul_comm ..))
    _ ≤ ∑ i ∈ A.divisors, ((A/i).totient : ℚ) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = _ := by rw [← Nat.cast_sum,Nat.sum_div_divisors,Nat.sum_totient]

/-- **Finite factorial-sieve bound for prime counting.** For every $t\ge1$ and every
nonnegative integer $x$, $\pi(x)\le\pi(t!)+x/H_t$. In particular, the coefficient of $x$
can be made arbitrarily small by choosing $t$ independently of $x$.

Source: N. Elkies, [*Elementary approaches I: Variations on a theme of Euclid*](https://people.math.harvard.edu/~elkies/M229.22/elem.pdf),
Exercise 6, p. 4, on sieving by residue classes; the quantitative factorial form is derived here. -/
public theorem primeCounting_le_factorial_sieve (x t : ℕ) (ht : 0 < t) :
    (x.primeCounting : ℝ) ≤ t.factorial.primeCounting + (x : ℝ) / harmonic t := by
  let A := t.factorial
  have hA : A ≠ 0 := Nat.factorial_ne_zero _
  have ht' : 0 < (harmonic t : ℝ) := by
    apply lt_of_lt_of_le _ (log_add_one_le_harmonic t)
    apply Real.log_pos; exact_mod_cast (by omega : 1 < t + 1)
  by_cases hx : A ≤ x
  · let q := (x-A)/A
    have H := Nat.primeCounting_add_le (a := A) hA (le_refl A) (x-A)
    rw [Nat.add_sub_of_le hx] at H
    have Hb : (x.primeCounting : ℝ) ≤ A.primeCounting + (A.totient : ℝ)*(q+1) := by exact_mod_cast H
    have Ht : (harmonic t : ℝ)*A.totient ≤ A := by
      exact_mod_cast harmonic_mul_totient_factorial_le t
    have Hc : A*(q+1) ≤ x := by
      have := Nat.div_mul_le_self (x-A) A
      dsimp [q]; rw [mul_add,mul_one,mul_comm A]; omega
    have Hb' : (A.totient : ℝ)*(q+1) ≤ (x:ℝ)/harmonic t := by
      apply (le_div_iff₀ ht').mpr
      calc
        _ = ((harmonic t : ℝ)*A.totient)*(q+1) := by ring
        _ ≤ A*(q+1 : ℝ) := mul_le_mul_of_nonneg_right Ht (by positivity)
        _ ≤ _ := by exact_mod_cast Hc
    exact Hb.trans (by dsimp [A] at *; linarith)
  · exact le_add_of_le_of_nonneg (by exact_mod_cast Nat.monotone_primeCounting (le_of_not_ge hx))
      (by positivity)

/-- **Zero density of the primes by a finite sieve.** The ratio of the number of primes at most
$n$ to $n$ tends to zero as $n$ tends to infinity. This follows by fixing a factorial sieve
and then taking its harmonic parameter arbitrarily large.

Source: N. Elkies, [*Elementary approaches I: Variations on a theme of Euclid*](https://people.math.harvard.edu/~elkies/M229.22/elem.pdf),
Exercise 6, p. 4; the factorial-sieve proof of the prime-density consequence is derived here. -/
public theorem tendsto_primeCounting_div_elementary :
    Tendsto (fun n : ℕ ↦ (n.primeCounting : ℝ) / n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr; intro ε hε
  obtain ⟨t,ht⟩ := exists_nat_gt (Real.exp (2/ε))
  have het : 2/ε < Real.log ((t+1:ℕ):ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr (by push_cast; linarith)
  have hT := het.trans_le (log_add_one_le_harmonic t)
  have he₀ := Real.exp_pos (2/ε)
  have ht₀ : 0<t := by exact_mod_cast he₀.trans ht
  have ht' : 0<(harmonic t:ℝ) := (by positivity : (0:ℝ)<2/ε).trans hT
  obtain ⟨N,hN⟩ := exists_nat_gt (2 * (t.factorial.primeCounting:ℝ) / ε)
  refine ⟨N+1,?_⟩; intro n hn
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hN' : (2*(t.factorial.primeCounting:ℝ))/ε < n :=
    hN.trans_le (by exact_mod_cast (by omega : N ≤ n))
  have hleft : (t.factorial.primeCounting:ℝ)/n < ε/2 := by
    rw [div_lt_iff₀ hn₀]; have := (div_lt_iff₀ hε).mp hN'; linarith
  have hright : 1/(harmonic t:ℝ) < ε/2 := by
    rw [div_lt_iff₀ ht']; have := (div_lt_iff₀ hε).mp hT; nlinarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((t.factorial.primeCounting:ℝ)+n/harmonic t)/n := by
      gcongr; exact primeCounting_le_factorial_sieve n t ht₀
    _ = (t.factorial.primeCounting:ℝ)/n + 1/(harmonic t:ℝ) := by field_simp
    _ < ε := by linarith

end MetaMathlibExt
