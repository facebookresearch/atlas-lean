/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Hom.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Subrings of the rationals and inverted primes

## References

* P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
  September 2026, §1, Exercise 33, p. 13.
-/

namespace MetaMathlibExt

private def allowed (S : Set {p : ℕ // p.Prime}) (n : ℕ) :=
  ∀ p : {p : ℕ // p.Prime}, p.val ∣ n → p ∈ S

private def ringOf (S : Set {p : ℕ // p.Prime}) : Subring ℚ where
  carrier := {x | allowed S x.den}
  zero_mem' := fun p h ↦ (p.property.not_dvd_one h).elim
  one_mem' := fun p h ↦ (p.property.not_dvd_one h).elim
  neg_mem' := by intro x hx; change allowed S (-x).den; simpa using hx
  add_mem' := by
    intro a b ha hb p hp; rcases p.property.dvd_mul.mp (hp.trans (Rat.add_den_dvd a b)) with h|h
    · exact ha p h
    · exact hb p h
  mul_mem' := by
    intro a b ha hb p hp; rcases p.property.dvd_mul.mp (hp.trans (Rat.mul_den_dvd a b)) with h|h
    · exact ha p h
    · exact hb p h

private lemma inv_den {A : Subring ℚ} {x : ℚ} (hx : x ∈ A) : (x.den:ℚ)⁻¹ ∈ A := by
  obtain ⟨a,b,hab⟩ := x.isCoprime_num_den
  have he : (a:ℚ)*x+b = (x.den:ℚ)⁻¹ := by
    have hn := x.num_div_den
    have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    nth_rw 1 [← hn]; field_simp; rw [mul_comm b] at hab; exact_mod_cast hab
  rw [← he]; exact A.add_mem (A.mul_mem (intCast_mem A _) hx) (intCast_mem A _)

/-- **Reduced-denominator test for a rational subring.**
Let $R$ be a unital subring of $\mathbb Q$. A rational number $x$ belongs to $R$ if and only
if $1/p\in R$ for every prime divisor $p$ of the positive denominator of $x$ in lowest terms.

Source: posed as an exercise in P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
§1, Exercise 33, p. 13. The membership test is derived here using Bézout's identity. -/
public theorem rat_subring_prime_denominator_iff (R : Subring ℚ) (x : ℚ) :
    x ∈ R ↔ ∀ p : ℕ, p.Prime → p ∣ x.den → (p : ℚ)⁻¹ ∈ R := by
  constructor
  · intro hx p hp h; obtain ⟨k,hk⟩ := h
    have he : (k:ℚ)*(x.den:ℚ)⁻¹ = (p:ℚ)⁻¹ := by
      have hk0 : k ≠ 0 := by intro hh; simp [hh] at hk
      rw [hk,Nat.cast_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hk0),one_mul]
    exact he ▸ R.mul_mem (natCast_mem R _) (inv_den hx)
  · intro H
    have inv (n : ℕ) : n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → (p:ℚ)⁻¹ ∈ R) → (n:ℚ)⁻¹ ∈ R := by
      induction n using Nat.recOnMul with
      | zero => simp
      | one => simp
      | prime p hp => exact fun _ h ↦ h p hp (dvd_refl p)
      | mul a b ha hb =>
        intro h hP; rw [Nat.cast_mul,mul_inv_rev]
        exact R.mul_mem (hb (right_ne_zero_of_mul h) (fun p hp hd ↦ hP p hp (hd.mul_left _)))
          (ha (left_ne_zero_of_mul h) (fun p hp hd ↦ hP p hp (hd.mul_right _)))
    have hh := R.mul_mem (intCast_mem R x.num) (inv x.den x.den_nz H)
    simpa only [← div_eq_mul_inv,x.num_div_den] using hh

/-- **Classification of unital subrings of the rationals.**
The unital subrings $R$ of $\mathbb Q$, ordered by inclusion, are order-isomorphic to sets of
positive rational primes, ordered by inclusion. The forward map sends $R$ to the primes $p$
with $1/p\in R$; the inverse allows exactly those primes in reduced denominators.

Source: posed as an exercise in P. Stevenhagen, [*Number Rings*](https://websites.math.leidenuniv.nl/algebra/ant.pdf),
§1, Exercise 33, p. 13. The order-isomorphism formulation is derived here. -/
public theorem rat_subrings_inverted_primes :
    ∃ e : Subring ℚ ≃o Set {p : ℕ // p.Prime}, (∀ R p, p ∈ e R ↔ (p.val : ℚ)⁻¹ ∈ R) ∧
      ∀ S x, x ∈ e.symm S ↔ ∀ p : {p : ℕ // p.Prime}, p.val ∣ x.den → p ∈ S := by
  let f (R : Subring ℚ) : Set {p : ℕ // p.Prime} := {p | (p.val:ℚ)⁻¹ ∈ R}
  have hl R : ringOf (f R) = R := by
    ext x; rw [rat_subring_prime_denominator_iff R x]
    exact ⟨fun h p hp hd ↦ h ⟨p,hp⟩ hd,fun h p hd ↦ h p.val p.property hd⟩
  have hr S : f (ringOf S) = S := by
    ext p; change allowed S ((p.val:ℚ)⁻¹).den ↔ p ∈ S
    have hd : ((p.val:ℚ)⁻¹).den = p.val := by simp [p.property.ne_zero]
    rw [hd]; refine ⟨fun h ↦ h p (dvd_refl _),fun h q hq ↦ ?_⟩
    obtain rfl : q=p := Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hq)
    exact h
  let e : Subring ℚ ≃o Set {p : ℕ // p.Prime} :=
    { toFun := f, invFun := ringOf, left_inv := hl, right_inv := hr, map_rel_iff' := by
        intro A B; constructor
        · intro H x hx; rw [← hl A] at hx; rw [← hl B]; exact fun p hp ↦ H (hx p hp)
        · intro H p hp; exact H hp }
  exact ⟨e,fun _ _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl⟩

end MetaMathlibExt
