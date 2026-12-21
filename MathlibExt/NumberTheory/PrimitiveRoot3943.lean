/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

/-!
# A primitive root at the prime 3943

The prime-power factors of 3942 are 2, 27 and 73. Three modular powers give elements
of precisely those orders, whose product has full order. For each claimed order $n$,
it suffices to test $n$ and its quotients by the prime divisors of $n$.
-/

namespace MathlibExt.NumberTheory

private lemma factors {p n : ℕ} (hp : p.Prime) (hd : p ∣ n) (hn : n ∣ 3942) :
    p = 2 ∨ p = 3 ∨ p = 73 := by
  have h : p ∣ 2*(3^3*73) := hd.trans hn
  rcases hp.dvd_mul.mp h with two|h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp two)
  rcases hp.dvd_mul.mp h with three|last
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      (hp.dvd_of_dvd_pow three)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp last))

/-- **Three primary components give a primitive root modulo 3943.**
The number $3943$ is prime, and modulo $3943$ we have $3^{1971} = -1$,
$3^{1314} = 1135$, $3^{146} = 2387$ and $2^{54} = 1406$. The residues $-1$, $2387$ and
$1406$ have exact orders $2$, $27$ and $73$ respectively. Their product $3314$ is the
generator reconstructed from these three components: it has full order $3942$. The
residue $3$ is a separate generator, also of order $3942$, and the residue $2$ has
order $219$.

Source: Keith Conrad, *Cyclicity of (ℤ/(p))×*, Example 7.8, pp. 8–9,
<https://kconrad.math.uconn.edu/blurbs/grouptheory/cyclicmodp.pdf>. -/
public theorem primitive_root_3943 :
    Nat.Prime 3943 ∧ (3 : ZMod 3943)^1971 = -1 ∧ (3 : ZMod 3943)^1314 = 1135 ∧
    (3 : ZMod 3943)^146 = 2387 ∧ (2 : ZMod 3943)^54 = 1406 ∧
    (-1 : ZMod 3943)*2387*1406 = 3314 ∧ orderOf (-1 : ZMod 3943) = 2 ∧
    orderOf (2387 : ZMod 3943) = 27 ∧ orderOf (1406 : ZMod 3943) = 73 ∧
    orderOf (3314 : ZMod 3943) = 3942 ∧ orderOf (3 : ZMod 3943) = 3942 ∧
    orderOf (2 : ZMod 3943) = 219 := by
  refine ⟨by norm_num1,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide); intro p hp hd
    rcases factors hp hd (by decide) with rfl|rfl|rfl <;> first | decide | norm_num at hd

end MathlibExt.NumberTheory
