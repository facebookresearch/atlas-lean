/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Finiteness and p-adic escape of the harmonic sums

After removing the terms with denominator divisible by the prime, the remainder of the
harmonic sum is integral at that prime. This propagates a lower norm bound from an index
to indices with that quotient on division by the prime.

## References

* Keith Conrad, *The p-adic growth of harmonic sums*, Theorem 3 and proof, p. 3,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/padicharmonicsum.pdf>.
-/

namespace MathlibExt.NumberTheory

open Filter

private lemma remainder_le (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicNorm p (harmonic n - harmonic (n/p)/p) ≤ 1 := by
  have hp : p.Prime := Fact.out
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ,Nat.succ_div]
    by_cases h : p ∣ n+1
    · simp only [h,ite_true,harmonic_succ]; have hmul : p*(n/p+1)=n+1 := by
        have hh := Nat.mul_div_cancel' h; rwa [Nat.succ_div,ite_eq_left h] at hh
      have he : (((n+1:ℕ):ℚ))⁻¹ = ((n/p:ℕ)+1:ℚ)⁻¹ / p := by
        rw [← hmul,Nat.cast_mul,Nat.cast_add_one,mul_inv_rev,div_eq_mul_inv]
      convert ih using 2; push_cast at he ⊢; rw [he]; ring
    · simp only [h,ite_false,add_zero]; rw [show harmonic n + (↑(n+1):ℚ)⁻¹ - harmonic (n/p)/p =
          (harmonic n-harmonic (n/p)/p)+(↑(n+1):ℚ)⁻¹ by ring]
      apply padicNorm.nonarchimedean.trans (max_le ih ?_)
      rw [← one_div,padicNorm.div,padicNorm.one,
        (padicNorm.nat_eq_one_iff (p := p) _).mpr h]; norm_num

/-- **When the p-adic norms of harmonic sums tend to infinity.**
Fix a prime $p$ and let $H_n=\sum_{j=1}^n1/j$, with $H_0=0$. Finitely many positive indices
$n$ have $H_n$ integral at $p$ if and only if $|H_n|_p$ tends to infinity. The underlying
congruence is $H_n-H_{\lfloor n/p\rfloor}/p\in\mathbb Z_p$.

Source: Keith Conrad, *The p-adic growth of harmonic sums*, Theorem 3 and proof, p. 3,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/padicharmonicsum.pdf>. -/
public theorem harmonic_padic_escape (p : ℕ) [Fact p.Prime] :
    (∀ n, padicNorm p (harmonic n - harmonic (n/p)/p) ≤ 1) ∧
    ({n : ℕ | 0 < n ∧ padicNorm p (harmonic n) ≤ 1}.Finite ↔
      Tendsto (fun n : ℕ ↦ padicNorm p (harmonic n)) atTop atTop) := by
  have hp : p.Prime := Fact.out
  have hp' : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  refine ⟨remainder_le p,?_,?_⟩
  · intro fin
    obtain ⟨B,hB⟩ := fin.bddAbove
    have high (k n : ℕ) (hn : p^k*(B+1) ≤ n) : (p:ℚ)^k < padicNorm p (harmonic n) := by
      induction k generalizing n with
      | zero => simp only [pow_zero,one_mul] at hn ⊢; by_contra! H; have := hB (show
                  n ∈ {n : ℕ | 0 < n ∧ padicNorm p (harmonic n) ≤ 1} from ⟨by omega,H⟩); omega
      | succ k ih =>
        have hj : p^k*(B+1) ≤ n/p := (Nat.le_div_iff_mul_le hp.pos).mpr
          (by simpa [pow_succ,mul_right_comm] using hn)
        have big := ih (n/p) hj
        have sc : padicNorm p (harmonic (n/p)/p) = (p:ℚ)*padicNorm p (harmonic (n/p)) := by
          rw [padicNorm.div,padicNorm.padicNorm_p_of_prime]; field_simp
        have large : (p:ℚ)^(k+1) < padicNorm p (harmonic (n/p)/p) := by rw [sc,pow_succ']; gcongr
        have sep := lt_of_le_of_lt (remainder_le p n) (lt_of_le_of_lt (one_le_pow₀ hp'.le) large)
        have aux := padicNorm.add_eq_max_of_ne sep.ne
        rw [sub_add_cancel,max_eq_right sep.le] at aux; rwa [aux]
    apply tendsto_atTop.mpr; intro z; obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt z hp'
    exact eventually_atTop.mpr ⟨_,fun n hn ↦ (hk.trans (high k n hn)).le⟩
  · intro H; obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp H) 2)
    apply (Set.finite_Iio N).subset; intro n hn; change n<N
    by_contra! h; have := hN n h; linarith [hn.2]

end MathlibExt.NumberTheory
