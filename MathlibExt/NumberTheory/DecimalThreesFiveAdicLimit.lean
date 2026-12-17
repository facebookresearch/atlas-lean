/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# The five-adic limit of decimal strings of threes ending in four

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, Example 7.22.
-/

namespace Padic
open Filter
open scoped Topology


/-- **Decimal strings ending in four converge to two thirds in the five-adic norm.**
Start with $4$ and replace $a$ by $10a-6$ at each step, obtaining $4,34,334,\ldots$.
With the initial index zero, $3a_n=10^{n+1}+2$. If $m>n$, the five-adic distance
between the corresponding terms is $5^{-(n+1)}$, and the sequence converges to $2/3$.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, Example 7.22, p. 115 (indices shifted by one). -/
public theorem decimal_threes_five_adic_limit :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let a := Nat.rec (motive := fun _ => ℤ) 4 (fun _ v => 10*v-6)
    (∀ n, 3*a n=10^(n+1)+2) ∧
      (∀ n m, n<m → ‖(Int.cast (a m) : ℚ_[5])-(Int.cast (a n) : ℚ_[5])‖=(1/5:ℝ)^(n+1)) ∧
      Tendsto (fun n : ℕ => (Int.cast (a n) : ℚ_[5])) atTop (𝓝 (2/3 : ℚ_[5])) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro a
  have num (n) : 3*a n=10^(n+1)+2 := by
    induction n with
    | zero => decide
    | succ n ih => change 3*(10*a n-6)=10^(n+1+1)+2; rw [pow_succ]; linarith
  have form (n) : (Int.cast (a n) : ℚ_[5])=(10^(n+1)+2)/3 := by
    apply (eq_div_iff (by norm_num)).mpr; rw [mul_comm]; exact_mod_cast num n
  have nt : ‖(10 : ℚ_[5])‖=1/5 := by
    rw [show (10:ℚ_[5])=2*5 by norm_num,norm_mul,show ‖(2:ℚ_[5])‖=1 from
      norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 2)]
    simpa [one_div] using norm_p (p := 5)
  have n3 : ‖(3:ℚ_[5])‖=1 := norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 3)
  have diff (n m : ℕ) (h : n<m) :
      ‖(Int.cast (a m) : ℚ_[5])-(Int.cast (a n) : ℚ_[5])‖=(1/5:ℝ)^(n+1) := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt h
    have unit : ‖(10:ℚ_[5])^(d+1)-1‖=1 := by
      have hpow : ‖(10:ℚ_[5])^(d+1)‖<1 := by
        rw [norm_pow,nt]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
      simpa using (norm_eq_of_norm_add_lt_right (z1 := (10:ℚ_[5])^(d+1)-1) (z2 := 1)
        (by simpa using hpow))
    rw [form (n+d+1),form n,
      show ∀ T S : ℚ_[5], (T+2)/3-(S+2)/3=(T-S)/3 by intros; ring,norm_div,n3,div_one]
    have eqn : n+d+1+1 = n+1+(d+1) := by omega
    rw [eqn,pow_add (10 : ℚ_[5]) (n+1) (d+1),←mul_sub_one,norm_mul,norm_pow,nt,unit,mul_one]
  refine ⟨num,diff,?_⟩
  have lt : ‖(10:ℚ_[5])‖<1 := by rw [nt]; norm_num
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt
  have ht' : Tendsto (fun n : ℕ => (10:ℚ_[5])^(n+1)) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul] using ht.mul_const 10
  simpa only [form,zero_add] using (ht'.add_const 2).div_const 3

end Padic
