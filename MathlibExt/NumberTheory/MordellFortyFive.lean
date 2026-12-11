/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
# No integral points on the Mordell curve with constant forty-five

## References

* Keith Conrad, *Examples of Mordell's equation*, Theorem 2.5.
-/

namespace Int

private lemma residueProduct (n : ℕ) (hn : n ≠ 0)
    (ok : ∀ p, Nat.Prime p → p ∣ n → p % 8 = 1 ∨ p % 8 = 7) : n%8=1 ∨ n%8=7 := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => decide
  | prime_mul p m hp ih =>
    have hm := ih (by intro h; simp [h] at hn)
      (fun q hq dq => ok q hq (dq.trans (dvd_mul_left m p)))
    have h := ok p hp (dvd_mul_right p m)
    rw [Nat.mul_mod]; rcases h with h|h <;> rcases hm with hm|hm <;> rw [h,hm] <;> decide

private lemma obstruct (D k y : ℤ) (pos : 0 < D) (bad : D % 8 = 3 ∨ D % 8 = 5)
    (three : ¬ 3 ∣ D) (scale : k = 3 ∨ k = 6) (div : D ∣ y ^ 2 - 2 * k ^ 2) : False := by
  have absD : (D.natAbs:ℤ)=D := by omega
  have tr : D.natAbs%8=1 ∨ D.natAbs%8=7 := by
    apply residueProduct _ (Int.natAbs_ne_zero.mpr pos.ne')
    intro p hp pd; let : Fact p.Prime := ⟨hp⟩
    have pi : (p:ℤ)∣D := absD ▸ (by exact_mod_cast pd : (p:ℤ) ∣ (D.natAbs:ℤ))
    have p2 : p≠2 := by rintro rfl; omega
    have p3 : p≠3 := by rintro rfl; exact three pi
    have kn : (k : ZMod p)≠0 := by
      have n2 : (2 : ZMod p)≠0 := by
        intro H; exact p2 ((Nat.dvd_prime Nat.prime_two).mp
          ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp H) |>.resolve_left hp.ne_one)
      have n3 : (3 : ZMod p)≠0 := by
        intro H; exact p3 ((Nat.dvd_prime Nat.prime_three).mp
          ((CharP.cast_eq_zero_iff (ZMod p) p 3).mp H) |>.resolve_left hp.ne_one)
      rcases scale with rfl|rfl
      · exact_mod_cast n3
      · push_cast
        exact (show (6:ZMod p)≠0 from (show (6:ZMod p)=2*3 by norm_num) ▸ mul_ne_zero n2 n3)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (pi.trans div)
    have h : (y:ZMod p)^2=2*(k:ZMod p)^2 := by push_cast at hz; linear_combination hz
    apply (ZMod.exists_sq_eq_two_iff p2).mp
    exact ⟨(y:ZMod p)/k,by rw [←sq,div_pow,h]; field_simp⟩
  omega

/-- **The Mordell curve with constant forty-five has no integral points.**
An integral point would force $x$ to be $3$ or $7$ modulo $8$. In each case a different
positive factor of $x^3\mp27$ has a prime divisor at which two must be both a square and
a nonsquare. The conclusion concerns integers, not rational points.

Source: Keith Conrad, [*Examples of Mordell's equation*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/mordelleqn1.pdf), Theorem 2.5, p. 3. -/
public theorem mordell_forty_five_no_integral_points (x y : ℤ) : y^2≠x^3+45 := by
  intro h
  have e8 := congrArg (Int.castRingHom (ZMod 8)) h
  have E : (y:ZMod 8)^2=(x:ZMod 8)^3+45 := by simpa using e8
  have res := (by decide : ∀ a b : ZMod 8, b^2=a^3+45 → a=3 ∨ a=7) _ _ E
  have ny : ¬3∣y := by
    rintro ⟨v,rfl⟩
    have E := congrArg (Int.castRingHom (ZMod 27)) h
    have H : (3*(v:ZMod 27))^2=(x:ZMod 27)^3+45 := by simpa using E
    exact (by decide : ∀ a b : ZMod 27, (3*b)^2≠a^3+45) _ _ H
  have nx : ¬3∣x := by
    rintro ⟨v,rfl⟩; apply ny; apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    have E := congrArg (Int.castRingHom (ZMod 3)) h
    have H : (y:ZMod 3)^2=0 := by
      simpa [show (3:ZMod 3)=0 by decide,show (45:ZMod 3)=0 by decide] using E
    exact (by decide : ∀ a : ZMod 3, a^2=0 → a=0) _ H
  have d3 (sg : ℤ) (hsg : sg=1 ∨ sg= -1) : ¬3∣x^2+sg*3*x+9 := by
    intro d; apply nx; have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr d
    push_cast at H; have e : (x:ZMod 3)^2=0 := by
      simpa [show (3:ZMod 3)=0 by decide,show (9:ZMod 3)=0 by decide] using H
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp ((by decide : ∀ a : ZMod 3, a^2=0 → a=0) _ e)
  rcases res with r|r
  · let D := x^2+3*x+9
    refine obstruct D 6 y (by dsimp [D]; nlinarith [sq_nonneg (2*x+3)]) (Or.inl ?_)
      (by simpa [D] using d3 1 (Or.inl rfl)) (Or.inr rfl) ?_
    · apply (ZMod.intCast_eq_intCast_iff D 3 8).mp; push_cast [D]; rw [r]; decide
    · exact ⟨x-3,by dsimp [D]; linear_combination h⟩
  · let D := x^2-3*x+9
    refine obstruct D 3 y (by dsimp [D]; nlinarith [sq_nonneg (2*x-3)]) (Or.inr ?_)
      (by simpa [D,sub_eq_add_neg] using d3 (-1) (Or.inr rfl)) (Or.inl rfl) ?_
    · apply (ZMod.intCast_eq_intCast_iff D 5 8).mp; push_cast [D]; rw [r]; decide
    · exact ⟨x+3,by dsimp [D]; linear_combination h⟩

end Int
