/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# The modulo-twenty table for a biquadratic Frobenius

## References

* J. S. Milne, *Class Field Theory*, version 4.03, Introduction, Exercise 0.15(b).
-/

namespace ZMod

private lemma radical_pow {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {F : Type*} [Field F] [Algebra (ZMod p) F] (n : ℤ) (x : F) (hx : x ^ 2 = n) :
    x ^ p = (legendreSym p n : F) * x := by
  have oddp := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  have h := congrArg (algebraMap (ZMod p) F) (legendreSym.eq_pow p n)
  simp only [map_intCast,map_pow] at h
  calc x^p = x^(2*(p/2)+1) := by congr 1; omega
       _ = _ := by rw [pow_succ,pow_mul,hx,←h]

/-- **Frobenius on the two quadratic generators modulo twenty.**
Let $p\ne2,5$ be prime and $F$ a field over $\mathbb F_p$ containing elements $i,s$ with
$i^2=-1$ and $s^2=5$. The $p$-power Frobenius fixes $i$ in the classes $1,9,13,17$ modulo
$20$ and negates it otherwise. It fixes $s$ in the classes $1,9,11,19$ modulo $20$ and
negates it otherwise. In particular, it fixes both generators exactly in classes $1,9$.

Source: posed as an exercise in J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020), Introduction, Exercise 0.15(b), p. 17. This is the residue-field computation of the two signs. -/
public theorem biquadratic_frobenius_signs_mod_twenty {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) {F : Type*} [Field F] [Algebra (ZMod p) F]
    {i s : F} (hi : i ^ 2 = -1) (hs : s ^ 2 = 5) :
    i ^ p = (if p % 20 ∈ ({1,9,13,17} : Finset ℕ) then i else -i) ∧
    s ^ p = (if p % 20 ∈ ({1,9,11,19} : Finset ℕ) then s else -s) := by
  have oddp := (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr hp2
  have non5 : p % 5 ≠ 0 := by
    intro h; exact hp5 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp.out).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have h₁ := radical_pow hp2 (-1) i (by simpa using hi)
  have h₂ := radical_pow hp2 5 s (by simpa using hs)
  rw [legendreSym.at_neg_one hp2] at h₁
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [show legendreSym p 5 = legendreSym 5 p from
    legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (by decide) hp2,
    legendreSym.mod 5] at h₂
  change s ^ p = (legendreSym 5 (↑(p % 5) : ℤ) : F) * s at h₂
  constructor
  · split_ifs with h
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rw [χ₄_nat_one_mod_four (by omega)] at h₁; simpa using h₁
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rw [χ₄_nat_three_mod_four (by omega)] at h₁; simpa using h₁
  · split_ifs with h
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      have e : p%5=1 ∨ p%5=4 := by omega
      rcases e with e | e <;> rw [e] at h₂ <;> norm_num at h₂ <;> exact h₂
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      have e : p%5=2 ∨ p%5=3 := by omega
      rcases e with e | e <;> rw [e] at h₂ <;> norm_num at h₂ <;> exact h₂

end ZMod
