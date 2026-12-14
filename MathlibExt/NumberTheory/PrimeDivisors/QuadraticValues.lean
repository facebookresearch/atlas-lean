/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Ring

/-!
# Determine the primes dividing three quadratic sequences and their inert powers

## References

* Keith Conrad, [*Euclidean proofs of Dirichlet’s theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dirichleteuclid.pdf), §1, examples pp. 1–2, and [*Fermat numbers and their factors*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/fermat-numbers-and-factors.pdf), §1 p. 1.
-/

namespace Int

private lemma divides_sq_value_iff (p : ℕ) [Fact p.Prime] (D : ℤ) :
    (∃ x : ℤ, (p : ℤ) ∣ x^2 - D) ↔ IsSquare (D : ZMod p) := by
  constructor
  · rintro ⟨x,hx⟩; refine ⟨x, ?_⟩
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hx
    push_cast at h; simpa only [← pow_two] using (sub_eq_zero.mp h).symm
  · rintro ⟨u,hu⟩; refine ⟨u.val, (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_⟩
    push_cast; rw [ZMod.natCast_zmod_val, hu, pow_two, sub_self]

/-- **Primes dividing three quadratic sequences.** A prime divides some value of $x^2+1$
exactly when it is $2$ or $1\pmod4$; for $x^2-2$ the odd classes are $1,7\pmod8$, and for
$x^2+2$ they are $1,3\pmod8$. Both of the latter sequences also have even values.

Source: K. Conrad, [*Euclidean proofs of Dirichlet’s theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dirichleteuclid.pdf),
§1, pp. 1–2, for $x^2+1$ and $x^2+2$; [*Fermat numbers and their factors*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/fermat-numbers-and-factors.pdf),
§1, p. 1, for the square classes of $2$; the converse for $x^2+2$ is derived here. -/
public theorem primes_dividing_quadratic_values {p : ℕ} (hp : p.Prime) :
    ((∃ x : ℤ, (p : ℤ) ∣ x ^ 2 + 1) ↔ p = 2 ∨ p % 4 = 1) ∧
    ((∃ x : ℤ, (p : ℤ) ∣ x ^ 2 - 2) ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7) ∧
    ((∃ x : ℤ, (p : ℤ) ∣ x ^ 2 + 2) ↔ p = 2 ∨ p % 8 = 1 ∨ p % 8 = 3) := by
  by_cases h2 : p = 2
  · subst p; simp only [true_or, iff_true]; exact ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have h₁ := divides_sq_value_iff p (-1)
  have h₂ := divides_sq_value_iff p 2
  have h₃ := divides_sq_value_iff p (-2)
  simp only [sub_neg_eq_add, Int.cast_neg, Int.cast_ofNat, Int.cast_one] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, ZMod.exists_sq_eq_neg_one_iff, ZMod.exists_sq_eq_two_iff h2,
    ZMod.exists_sq_eq_neg_two_iff h2]; simp [h2]; omega

/-- **Powers of an inert prime in a binary norm.** Suppose $D$ is not a square modulo a prime
$p$. For all integer $x,y$ and natural $k$, $p^{2k}$ divides $x^2-Dy^2$ exactly when $p^k$
divides both $x$ and $y$.

Source: K. Conrad, [*Euclidean proofs of Dirichlet’s theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dirichleteuclid.pdf),
§1, pp. 1–2, for the restriction by quadratic residues; the homogeneous prime-power test is
derived by cancelling a common factor of $p$ in the coordinates. -/
public theorem even_power_dvd_binary_norm_iff {p : ℕ} [Fact p.Prime] {D : ℤ}
    (hD : ¬IsSquare (D : ZMod p)) (k : ℕ) (x y : ℤ) :
    (p : ℤ) ^ (2 * k) ∣ x ^ 2 - D * y ^ 2 ↔ (p : ℤ) ^ k ∣ x ∧ (p : ℤ) ^ k ∣ y := by
  have hn : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    constructor
    · intro H
      have hp := (dvd_pow_self (p : ℤ) (by omega : 2 * (k+1) ≠ 0)).trans H
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := jacobiSym.prime_dvd_of_eq_neg_one
        (ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr hD) hp
      have h : (p : ℤ)^(2*k) ∣ a^2-D*b^2 := by
        apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hn)).mp
        convert H using 1 <;> ring
      obtain ⟨ha,hb⟩ := (ih a b).mp h
      rw [pow_succ']; exact ⟨mul_dvd_mul_left _ ha, mul_dvd_mul_left _ hb⟩
    · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
      exact ⟨a^2-D*b^2, by rw [mul_comm 2, pow_mul]; ring⟩

end Int
