/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.NumberTheory.PrimePowAddOneEqSq
import MathlibExt.NumberTheory.SteuerwaldThreePerfect
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Squares that split into a power of two and a power of a small odd prime

## References

* K. Laipaporn, S. Wananiyakul and P. Khachorncharoenkul, [*On the Diophantine Equation $3^x+p5^y=z^2$*](https://thaiscience.info/Journals/Article/WJST/10990501.pdf),
  introduction, discussion of Acu [2] and Sroysang [6].
-/

namespace Nat

-- Once the first exponent is even, the two factors of the difference of squares are
-- powers of p. They cannot both be divisible by p, since their difference is a power of two.
private theorem split_odd_prime {p u y z : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    (h : (2 ^ u) ^ 2 + p ^ y = z ^ 2) : z = 2 ^ u + 1 ∧ p ^ y = 2 ^ (u + 1) + 1 := by
  let a := 2 ^ u
  have hlt : a < z := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (by
    change (2 ^ u) ^ 2 < z ^ 2; have := Nat.pow_pos hp.pos (n := y); omega)
  have hfac : (z + a) * (z - a) = p ^ y := by rw [← Nat.sq_sub_sq, ← h]; simp [a]
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro _ hfac)
  obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).mp (Dvd.intro_left _ hfac)
  have h₁ : s ≠ 0 := by rintro rfl; simp at hs; have : 0 < a := Nat.two_pow_pos u; omega
  have h₂ : t = 0 := by
    by_contra h₂
    have H := Nat.dvd_sub (hs ▸ dvd_pow_self p h₁) (ht ▸ dvd_pow_self p h₂)
    have E : z + a - (z - a) = 2 ^ (u + 1) := by rw [pow_succ]; dsimp [a] at *; omega
    rw [E] at H
    exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow H))
  rw [h₂, pow_zero] at ht
  have H : z = a + 1 := by omega
  exact ⟨H, by rw [← hfac, ht, mul_one, pow_succ, H]; dsimp [a]; ring⟩

private theorem even_of_nonsquare_two {p x y z : ℕ} [Fact p.Prime]
    (hp₂ : (2 : ZMod p) ≠ 0) (hy : 0 < y)
    (hn : ¬IsSquare (2 : ZMod p)) (h : 2 ^ x + p ^ y = z ^ 2) : Even x := by
  apply (Nat.even_or_odd x).resolve_right
  rintro ⟨k, rfl⟩
  have H := congrArg (Nat.cast : ℕ → ZMod p) h
  push_cast at H
  rw [ZMod.natCast_self, zero_pow hy.ne', add_zero, pow_add, pow_one, pow_mul' (2 : ZMod p)] at H
  apply hn
  apply (isSquare_iff_exists_sq (2 : ZMod p)).mpr
  refine ⟨(z : ZMod p) / (2 ^ k), ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hp₂))]
  linear_combination H

/-- **Squares of the form $2^x+3^y$.** For nonnegative exponents and nonnegative square root,
$2^x+3^y=z^2$ holds exactly for $(x,y,z)=(0,1,2),(3,0,3),(4,2,5)$.

Source: K. Laipaporn, S. Wananiyakul and P. Khachorncharoenkul, [*On the Diophantine Equation $3^x+p5^y=z^2$*](https://thaiscience.info/Journals/Article/WJST/10990501.pdf),
introduction, classification attributed there to Sroysang [6]. -/
public theorem two_pow_add_three_pow_eq_sq_iff (x y z : ℕ) :
    2 ^ x + 3 ^ y = z ^ 2 ↔
      (x, y, z) = (0, 1, 2) ∨ (x, y, z) = (3, 0, 3) ∨ (x, y, z) = (4, 2, 5) := by
  constructor
  · intro h
    by_cases hx : x = 0
    · subst x
      have H := (MetaMathlibExt.prime_pow_add_one_eq_sq_iff Nat.prime_three y z).mp
        (by simpa [add_comm] using h)
      norm_num at H ⊢; tauto
    by_cases hy : y = 0
    · subst y
      have H := (MetaMathlibExt.prime_pow_add_one_eq_sq_iff Nat.prime_two x z).mp (by simpa using h)
      norm_num at H ⊢; tauto
    have ev : Even x := even_of_nonsquare_two (p := 3) (by decide) (by omega) (by decide +kernel) h
    obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp ev
    have H := split_odd_prime Nat.prime_three (by decide) (u := u) (y := y) (z := z)
      (by rwa [← pow_mul, Nat.mul_comm u 2, ← hu])
    have pp := MetaMathlibExt.pillai_equations_two_pow_three_pow.1 (u + 1) y |>.mp
      (show (2 : ℤ) ^ (u + 1) - 3 ^ y = -1 by
        have e : (3 : ℤ) ^ y = 2 ^ (u + 1) + 1 := by exact_mod_cast H.2
        omega)
    rcases pp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · omega
    · right; right
      have hu₂ : u = 2 := by omega
      simp [hu₂, hu, H.1, h₂]
  · rintro (H|H|H) <;> simp only [Prod.mk.injEq] at H <;> obtain ⟨rfl, rfl, rfl⟩ := H <;> decide

/-- **Squares of the form $2^x+5^y$.** For nonnegative exponents and nonnegative square root,
$2^x+5^y=z^2$ holds exactly for $(x,y,z)=(3,0,3)$ and $(2,1,3)$.

Source: K. Laipaporn, S. Wananiyakul and P. Khachorncharoenkul, [*On the Diophantine Equation $3^x+p5^y=z^2$*](https://thaiscience.info/Journals/Article/WJST/10990501.pdf),
introduction, classification attributed there to Acu [2]. -/
public theorem two_pow_add_five_pow_eq_sq_iff (x y z : ℕ) :
    2 ^ x + 5 ^ y = z ^ 2 ↔ (x, y, z) = (3, 0, 3) ∨ (x, y, z) = (2, 1, 3) := by
  constructor
  · intro h
    by_cases hx : x = 0
    · subst x
      have H := (MetaMathlibExt.prime_pow_add_one_eq_sq_iff Nat.prime_five y z).mp
        (by simpa [add_comm] using h)
      simp only [Prod.mk.injEq] at H; omega
    by_cases hy : y = 0
    · subst y
      have H := (MetaMathlibExt.prime_pow_add_one_eq_sq_iff Nat.prime_two x z).mp (by simpa using h)
      norm_num at H ⊢; tauto
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    obtain ⟨u, hu⟩ := even_iff_exists_two_mul.mp
      (even_of_nonsquare_two (p := 5) (by decide) (by omega) (by decide +kernel) h)
    have H := split_odd_prime Nat.prime_five (by decide) (u := u) (y := y) (z := z)
      (by rwa [← pow_mul, Nat.mul_comm u 2, ← hu])
    have hu₁ : 0 < u := by omega
    have hu₂ : u = 1 := by
      rcases Nat.even_or_odd y with ⟨k, hk⟩ | ⟨k, hk⟩
      · have E : 2 ^ (u + 1) + 1 = (5 ^ k) ^ 2 := by rw [← H.2, ← pow_mul, mul_two, ← hk]
        have := (MetaMathlibExt.prime_pow_add_one_eq_sq_iff Nat.prime_two (u + 1) (5 ^ k)).mp E
        simp only [Prod.mk.injEq] at this
        have hk' : 1 ≤ k := by omega
        have := (Nat.le_self_pow (by omega : k ≠ 0) 5); omega
      · by_contra hn
        have e : 2 ^ (u + 1) % 8 = 0 := by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ u + 1)
          rw [hd, pow_add]; omega
        have f := congrArg (Nat.cast : ℕ → ZMod 8) H.2
        push_cast at f
        rw [hk, pow_add, pow_mul, show (5 : ZMod 8) ^ 2 = 1 by decide,
          one_pow, pow_one, one_mul] at f
        have d : (2 : ZMod 8) ^ (u + 1) = 0 := by
          rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
          exact Nat.dvd_of_mod_eq_zero e
        rw [d, zero_add] at f; exact (by decide : (5 : ZMod 8) ≠ 1) f
    have hy₁ := Nat.pow_right_injective (by decide : 2 ≤ 5)
      (show 5 ^ y = 5 ^ 1 by simpa [hu₂] using H.2)
    right; simp [hu, hu₂, hy₁, H.1]
  · rintro (H|H) <;> simp only [Prod.mk.injEq] at H <;> obtain ⟨rfl, rfl, rfl⟩ := H <;> decide

end Nat
