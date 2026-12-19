/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Kohnen's construction of prime quadratic nonresidues

## References

* P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
  author's 2017 draft, Chapter 7, Exercise 7, p. 67.
-/

namespace MetaMathlibExt
open Finset

private lemma prime_three {v : ℕ} (h : v % 4 = 3) : ∃ p, Nat.Prime p ∧ p ∣ v ∧ p % 4 = 3 := by
  induction v using induction_on_primes with
  | zero => simp at h
  | one => simp at h
  | prime_mul p a hp ih =>
    have T : ∀ i j : Fin 4, (i.val*j.val)%4=3 → i.val=3 ∨ j.val=3 := by decide
    rw [Nat.mul_mod] at h
    rcases T ⟨p%4,by omega⟩ ⟨a%4,by omega⟩ h with hh|hh
    · exact ⟨p,hp,dvd_mul_right p a,hh⟩
    · obtain ⟨q,hq,hd,hres⟩ := ih hh; exact ⟨q,hq,hd.mul_left p,hres⟩

/-- **Kohnen's construction of large primes with a prescribed nonsquare.**
Let $d$ be a natural number congruent to three modulo four. Given a natural bound $X\ge2$,
let $T$ be the product of primes at most $X$ that do not divide $d$. Then $T^2+d$ has a prime
divisor congruent to three modulo four. Moreover, every prime divisor $p$ of $T^2+d$ congruent to
three modulo four satisfies $p>X$ and $d^{(p-1)/2}\equiv-1\pmod p$, and $d$ is not a square
modulo $p$.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 7, Exercise 7(a–c) (Kohnen), p. 67. Dropping squarefreeness from
the residue statement is derived here; no identification of the integer ring is needed. -/
public theorem kohnen_large_prime_nonresidue {d X : ℕ} (hd : d % 4 = 3) (hX : 2 ≤ X) :
    let T := ∏ q ∈ (range (X+1)).filter (fun q ↦ q.Prime ∧ ¬q ∣ d), q
    (∃ p : ℕ, p.Prime ∧ p ∣ T^2+d ∧ p % 4 = 3) ∧
    ∀ p : ℕ, p.Prime → p ∣ T^2+d → p % 4 = 3 →
      X < p ∧ (d : ZMod p) ^ (p / 2) = -1 ∧ ¬IsSquare (d : ZMod p) := by
  let S := (range (X+1)).filter (fun q ↦ q.Prime ∧ ¬q ∣ d)
  let T := ∏ i ∈ S, i
  refine ⟨?_, ?_⟩
  · have h2 : 2 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two, by omega⟩
    obtain ⟨a, ha⟩ := (dvd_prod_of_mem (fun i : ℕ ↦ i) h2 : 2 ∣ T)
    change T = 2 * a at ha
    have he : 4 ∣ T^2 := ⟨a^2, by rw [ha]; ring⟩
    exact prime_three (show (T^2+d) % 4 = 3 by omega)
  intro p hp hP h3
  have hpd : ¬p ∣ d := by
    intro h
    have hpt := hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left h).mpr hP)
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun i : ℕ ↦ i)).mp hpt
    have H := (mem_filter.mp hq).2
    exact H.2 (((Nat.prime_dvd_prime_iff_eq hp H.1).mp hpq) ▸ h)
  have hpt : ¬p ∣ T := fun h ↦
    hpd ((Nat.dvd_add_iff_right (h.trans (dvd_pow_self T (by decide : 2 ≠ 0)))).mpr hP)
  have hgt : X < p := by
    by_contra! H
    exact hpt (dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpd⟩))
  let : Fact p.Prime := ⟨hp⟩
  have hmod : (T : ZMod p)^2 + d = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hP
  have hne : (T : ZMod p) ≠ 0 := fun h ↦ hpt ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hd0 : (d : ZMod p) ≠ 0 := fun h ↦ hpd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hns : ¬IsSquare (d : ZMod p) := by
    rintro ⟨z, hz⟩
    apply (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp _ h3
    refine ⟨z / T, ?_⟩
    field_simp
    linear_combination -hmod + hz
  refine ⟨hgt, ?_, hns⟩
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hd0 with h | h
  · exact absurd ((ZMod.euler_criterion p hd0).mpr h) hns
  · exact h

/-- **Infinitely many nonresidue primes in the class three modulo four.**
For each natural number $d\equiv3\pmod4$, infinitely many rational primes $p\equiv3\pmod4$
have the property that $d$ is not a square in the field with $p$ elements.

Source: posed as an exercise in P. Pollack, [*A Conversational Introduction to Algebraic Number Theory*](https://pollack.uga.edu/#books),
author's draft, Chapter 7, Exercise 7, p. 67; the nonsquarefree case is derived here. -/
public theorem kohnen_infinite_nonresidue_primes {d : ℕ} (hd : d % 4 = 3) :
    {p : ℕ | p.Prime ∧ p % 4 = 3 ∧ ¬ IsSquare (d : ZMod p)}.Infinite := by
  apply Set.infinite_of_forall_exists_gt; intro N
  obtain ⟨⟨p, hp, hP, hr⟩, hall⟩ := kohnen_large_prime_nonresidue hd (by omega : 2 ≤ N+2)
  obtain ⟨hgt, -, hs⟩ := hall p hp hP hr
  exact ⟨p, ⟨hp, hr, hs⟩, by omega⟩

end MetaMathlibExt
