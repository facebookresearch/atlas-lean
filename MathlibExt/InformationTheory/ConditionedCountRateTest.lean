/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace InformationTheory
open Finset Real

/-- **Conditional count-rate comparison with an unknown common intensity.**
At exposures $a,b>0$ the independent counts have Poisson means $\lambda r a$ and
$\lambda b$. Given their total, the first count is binomial with odds $ra/b$, independent
of the unknown positive scale $\lambda$. For any total, an upper threshold randomized at
its boundary is most powerful against every $r>1$, among all tests of no larger conditional
size under $r=1$. The same threshold rule works simultaneously for all those alternatives.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson likelihood) and Exercise III.1, p. 329
(randomized binary tests).
Proved here: the nuisance-free conditional law and simultaneous threshold optimality.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem conditioned_count_rate_test (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    let P := fun (x : ℝ) (k : ℕ) => exp (-x)*x^k/k.factorial
    let B := fun r (k : ℕ) => (n.choose k:ℝ)*(r*a)^k*b^(n-k)/(r*a+b)^n
    let E := fun r (f : ℕ → ℝ) => ∑ k ∈ range (n+1),B r k*f k
    (∀ r > 0, (∑ k ∈ range (n+1),B r k)=1 ∧
      ∀ l > 0,∀ k≤n,P (l*(r*a)) k*P (l*b) (n-k)=P (l*(r*a+b)) n*B r k) ∧
      ∀ c : ℕ,∀ z∈Set.Icc (0:ℝ) 1,let T := fun k => if c<k then 1 else if c=k then z else 0
        ∀ f : ℕ → ℝ,(∀ k≤n,f k∈Set.Icc (0:ℝ) 1) → E 1 f≤E 1 T → ∀ r>1,E r f≤E r T := by
  intro P B E
  constructor
  · intro r hr; have den := add_pos (mul_pos hr ha) hb
    constructor
    · dsimp only [B]; rw [←sum_div]; apply (div_eq_one_iff_eq (pow_ne_zero _ den.ne')).mpr
      rw [add_pow]; apply sum_congr rfl; intros; ring
    · intro l hl k hk; have co : (n.choose k:ℝ)*k.factorial*(n-k).factorial=n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
      have sums : l^k*l^(n-k)=l^n := by rw [←pow_add,Nat.add_sub_of_le hk]
      dsimp only [P,B]; rw [mul_pow,mul_pow,mul_pow,
        show -(l*(r*a+b))= -(l*(r*a)) + -(l*b) by ring,exp_add]
      have nz : (n.choose k:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos hk).ne'
      simp only [mul_pow]; rw [←co,←sums]; field_simp [den.ne',nz]
  · intro c z hz T f bound size r gt
    let A := ((a+b)/(r*a+b))^n
    have rp := zero_lt_one.trans gt; have den := add_pos (mul_pos rp ha) hb
    have scale : 0<A := pow_pos (div_pos (add_pos ha hb) den) _
    have factor k : B r k=(A*r^k)*B 1 k := by
      dsimp only [B,A]; rw [one_mul,mul_pow,div_pow]; field_simp [den.ne',(add_pos ha hb).ne']
    have wpos k : 0≤B 1 k := by dsimp only [B]; positivity
    have pt k (hk : k∈range (n+1)) : B r k*(f k-T k)≤A*r^c*(B 1 k*(f k-T k)) := by
      rw [factor]; have limits := bound k (by simpa using mem_range.mp hk)
      rcases lt_trichotomy k c with lo|eq|hi
      · have zero : T k=0 := by simp [T,lo.not_gt,lo.ne.symm]
        rw [zero,sub_zero]; have le := pow_le_pow_right₀ gt.le lo.le
        nlinarith only [mul_nonneg (mul_nonneg scale.le (sub_nonneg.mpr le))
          (mul_nonneg (wpos k) limits.1)]
      · rw [eq]; exact le_of_eq (by ring)
      · have one : T k=1 := by simp [T,hi]
        rw [one]; have le := pow_le_pow_right₀ gt.le hi.le
        nlinarith only [mul_nonneg (mul_nonneg scale.le (sub_nonneg.mpr le))
          (mul_nonneg (wpos k) (sub_nonneg.mpr limits.2))]
    have tot := sum_le_sum pt; rw [←mul_sum] at tot; simp_rw [mul_sub,sum_sub_distrib] at tot
    change E r f-E r T≤A*r^c*(E 1 f-E 1 T) at tot
    have non := mul_nonpos_of_nonneg_of_nonpos (mul_pos scale (pow_pos rp c)).le
      (sub_nonpos.mpr size)
    linarith only [tot,non]

end InformationTheory
