/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime and composite values of the Eisenstein norm

## References

* P. Moree, [*Counting numbers in multiplicative sets: Landau versus Ramanujan*](https://arxiv.org/abs/1110.0708v1),
  §6, p. 11.

* S. Charlton, [*Primes of the form $x^2+ny^2$*](https://www.math.uni-hamburg.de/en/personen/charlton/teaching/primes_17/primes.pdf),
  2017, §2, Exercise 2.10, p. 17 (the discriminant $-12$ form).
-/

namespace MetaMathlibExt

private abbrev E (x y : ℤ) := x ^ 2 + x * y + y ^ 2
private def rep (n : ℕ) := ∃ x y : ℤ, E x y = (n : ℤ)

private lemma split_root (p : ℕ) (hp : p.Prime) (h : p % 3 = 1) :
    ∃ r : ZMod p, r ^ 2 + r + 1 = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 (by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]; omega)
  have h₁ : (u : ZMod p) ≠ 1 := by
    intro he; have he' : u = 1 := Units.ext he
    simp [he'] at hu
  have h₃ : (u : ZMod p) ^ 3 = 1 := by
    have H := pow_orderOf_eq_one u; rw [hu] at H
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val H
  exact ⟨u,(mul_eq_zero.mp (show ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 by
    linear_combination h₃)).resolve_left (sub_ne_zero.mpr h₁)⟩

private lemma split_rep (p : ℕ) (hp : p.Prime) (h : p % 3 = 1) : rep p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr⟩ := split_root p hp h
  let s := p.sqrt
  let f (z : Fin (s + 1) × Fin (s + 1)) : ZMod p := z.1.val - r * z.2.val
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simpa [s,Fintype.card_prod] using Nat.lt_succ_sqrt p)
  let x : ℤ := (a.1.val : ℤ) - b.1.val
  let y : ℤ := (a.2.val : ℤ) - b.2.val
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hh; apply hab; apply Prod.ext <;> apply Fin.ext <;> dsimp [x,y] at hh <;> omega
  have hpos : 0 < E x y := by
    rcases hxy with h₁ | h₁
    all_goals nlinarith [sq_nonneg (x + y),sq_nonneg x,sq_nonneg y,sq_pos_of_ne_zero h₁]
  have hcon : (x : ZMod p) = r * (y : ZMod p) := by
    dsimp [x, y, f] at *; push_cast; linear_combination he
  have hd : (p : ℤ) ∣ E x y := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    dsimp [E]; push_cast; rw [hcon]; linear_combination (y : ZMod p) ^ 2 * hr
  obtain ⟨k,hk⟩ := hd
  have hs : s ^ 2 < p := lt_of_le_of_ne (Nat.sqrt_le' _) (by
    intro H; exact hp.not_isSquare ⟨s,by simpa only [sq] using H.symm⟩)
  have hx : |x| ≤ (s : ℤ) := by
    apply abs_le.mpr; dsimp [x]; have := a.1.isLt; have := b.1.isLt; omega
  have hy : |y| ≤ (s : ℤ) := by
    apply abs_le.mpr; dsimp [y]; have := a.2.isLt; have := b.2.isLt; omega
  have hnorm : E x y ≤ 3 * (s : ℤ) ^ 2 := by
    have h₁ := mul_self_le_mul_self (abs_nonneg x) hx
    have h₂ := mul_self_le_mul_self (abs_nonneg y) hy
    rw [abs_mul_abs_self] at h₁ h₂
    dsimp [E]; nlinarith only [h₁,h₂,sq_nonneg (x - y)]
  have Hp : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have Hs : (s : ℤ) ^ 2 < p := by exact_mod_cast hs
  have hk₀ : 0 < k := pos_of_mul_pos_right (hk ▸ hpos) Hp.le
  have hk₃ : k < 3 := by apply lt_of_mul_lt_mul_left (a := (p : ℤ)) _ Hp.le; linarith
  have hodd := hp.odd_of_ne_two (by omega : p ≠ 2)
  have hk₂ : k ≠ 2 := by
    rintro rfl
    have he' := congrArg (Int.castRingHom (ZMod 4)) hk
    have hc : ((p : ZMod 4) * 2) = 2 := by
      obtain ⟨m,hm⟩ := hodd; rw [hm]; push_cast
      exact (show ∀ z : ZMod 4, (2 * z + 1) * 2 = 2 by decide) _
    exact (show ∀ a b : ZMod 4, a ^ 2 + a * b + b ^ 2≠2 by decide) x y (by simpa [E,hc] using he')
  have hk₁ : k = 1 := by omega
  exact ⟨x,y,by simpa [hk₁] using hk⟩

private lemma inert_dvd (p : ℕ) (hp : p.Prime) (hi : p % 3 = 2) (x y : ℤ) (hn : (p : ℤ) ∣ E x y) :
    (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hn
  change ((x ^ 2 + x * y + y ^ 2 : ℤ) : ZMod p) = 0 at h; push_cast at h
  by_cases hy : (y : ZMod p) = 0
  · have hx : (x : ZMod p) = 0 := by simpa [hy] using h
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hx,
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hy⟩
  · let t : ZMod p := x / y
    have ht : t ^ 2 + t + 1 = 0 := by dsimp [t]; field_simp; linear_combination h
    have ht₃ : t ^ 3 = 1 := by linear_combination (t - 1) * ht
    have ht₁ : t ≠ 1 := by
      rintro he; rw [he] at ht
      have hz : ((3 : ℕ) : ZMod p) = 0 := by linear_combination ht
      have hd := (ZMod.natCast_eq_zero_iff ..).mp hz
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h|h <;> omega
    have ho : orderOf t = 3 :=
      ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one ht₃)).resolve_left
        (fun h ↦ ht₁ (orderOf_eq_one_iff.mp h))
    have hdiv := ZMod.orderOf_dvd_card_sub_one (a := t) (by rintro he; simp [he] at ht₃)
    rw [ho] at hdiv; omega

private lemma rep_mul {a b : ℕ} (ha : rep a) (hb : rep b) : rep (a * b) := by
  obtain ⟨x,y,h⟩ := ha; obtain ⟨u,v,k⟩ := hb
  refine ⟨x * u - y * v,x * v + y * u + y * v,?_⟩
  push_cast; rw [← h,← k]; dsimp [E]; ring

private lemma rep_pow {n : ℕ} (h : rep n) (k : ℕ) : rep (n ^ k) := by
  induction k with
  | zero => exact ⟨1,0,by simp [E]⟩
  | succ k ih => rw [pow_succ]; exact rep_mul ih h

private lemma even_exp {n : ℕ} (hn : 0 < n) (hr : rep n) {p : ℕ} (hp : p.Prime) (hi : p % 3 = 2) :
    Even (n.factorization p) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨x,y,hxy⟩ := hr
      have hdz : (p : ℤ) ∣ E x y := hxy ▸ Int.natCast_dvd_natCast.mpr hd
      obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩ := inert_dvd p hp hi x y hdz
      let m := (E a b).toNat
      have he : E a b = (m : ℤ) :=
        (Int.toNat_of_nonneg (by
          dsimp [E]
          nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b])).symm
      have hn' : n = p ^ 2 * m := by
        exact_mod_cast (show (n : ℤ) = (p : ℤ) ^ 2 * (m : ℤ) by rw [← hxy,← he]; dsimp [E]; ring)
      have hm : 0 < m := by by_contra! hz; simp [show m = 0 by omega] at hn'; omega
      have hlt : m < n := hn' ▸ (by
        have h₂ : 2 ≤ p ^ 2 := by nlinarith [hp.two_le]
        nlinarith [Nat.mul_le_mul_right m h₂])
      have hs := ih m hlt hm ⟨a,b,he⟩
      rw [hn',Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm.ne',Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]
      exact (by decide : Even 2).add hs
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- **The prime-exponent test for an Eisenstein norm.** A positive integer $n$ has the form
$x^2+xy+y^2$ with $x,y$ integers if and only if every prime congruent to $2$ modulo $3$ has
even exponent in $n$.

Source: P. Moree, [*Counting numbers in multiplicative sets: Landau versus Ramanujan*](https://arxiv.org/abs/1110.0708v1),
§6, p. 11, description of the represented integers of the hexagonal lattice. -/
public theorem eisenstein_norm_rep_iff (n : ℕ) (hn : 0 < n) :
    (∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = (n : ℤ)) ↔
      ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p) := by
  constructor
  · exact fun h p hp hi ↦ even_exp hn h hp hi
  · intro H
    change rep n
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => exact ⟨1,0,by norm_num [E]⟩
    | prime_pow p e hp _ =>
      by_cases hi : p % 3 = 2
      · have he := H p hp hi
        rw [Nat.factorization_pow,Finsupp.smul_apply,hp.factorization_self,
          smul_eq_mul,mul_one] at he
        obtain ⟨j,rfl⟩ := he
        exact ⟨(p : ℤ) ^ j,0,by simp [E,pow_add,pow_two]⟩
      · apply rep_pow _ e
        by_cases he : p = 3
        · subst p; exact ⟨1,1,by decide⟩
        · exact split_rep p hp (by
          have hd : ¬ 3 ∣ p := fun hd ↦
            ((Nat.dvd_prime hp).mp hd).elim (by decide) (fun e ↦ he e.symm)
          omega)
    | coprime a b ha hb hc ia ib =>
      apply rep_mul <;> first | apply ia | apply ib
      all_goals try omega
      all_goals
        intro p hp hi
        have h := H p hp hi
        rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at h
      all_goals by_cases hd : p ∣ a <;> by_cases he : p ∣ b
      all_goals first
        | exact False.elim (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,he⟩ hc)
        | simp [Nat.factorization_eq_zero_of_not_dvd (by assumption)]
        | simpa [Nat.factorization_eq_zero_of_not_dvd (by assumption)] using h

/-- **Primes represented by the Eisenstein norm.** A prime $p$ has the form $x^2+xy+y^2$
with $x,y$ integers if and only if $p=3$ or $p\equiv1\pmod3$.

Source: P. Moree, [*Counting numbers in multiplicative sets: Landau versus Ramanujan*](https://arxiv.org/abs/1110.0708v1),
§6, p. 11, description of the represented integers of the hexagonal lattice;
the prime specialization is derived here. -/
public theorem prime_eisenstein_norm_rep_iff (p : ℕ) (hp : p.Prime) :
    (∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = (p : ℤ)) ↔ p = 3 ∨ p % 3 = 1 := by
  constructor
  · intro h
    by_contra! hh
    have hi : p % 3 = 2 := by
      have hd : ¬ 3 ∣ p := fun h ↦ ((Nat.dvd_prime hp).mp h).elim (by decide) (fun e ↦ hh.1 e.symm)
      omega
    have he := even_exp hp.pos h hp hi
    rw [hp.factorization_self] at he; exact (by decide : ¬Even 1) he
  · rintro (rfl|h)
    · exact ⟨1,1,by decide⟩
    · exact split_rep p hp h


-- The diagonal form and the Eisenstein norm have identical sets of integral values.
-- One of x, y, x+y is even, and conjugation and rotation allow that coordinate to be halved.
private lemma diagonal_iff (n : ℤ) : (∃ a b : ℤ, a ^ 2 + 3 * b ^ 2 = n) ↔
    ∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = n := by
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a - b, 2 * b, by ring⟩
  · rintro ⟨x, y, rfl⟩
    have half (a b : ℤ) (hb : Even b) : ∃ c d : ℤ, c ^ 2 + 3 * d ^ 2 = E a b := by
      obtain ⟨d, rfl⟩ := hb
      exact ⟨a + d, d, by dsimp [E]; ring⟩
    by_cases hy : Even y
    · exact half x y hy
    by_cases hx : Even x
    · obtain ⟨c, d, h⟩ := half y x hx
      exact ⟨c, d, by dsimp [E] at h; linear_combination h⟩
    · have he : Even (x + y) := by
        rw [Int.even_iff] at *; omega
      obtain ⟨c, d, h⟩ := half (-x) (x + y) he
      exact ⟨c, d, by dsimp [E] at h; linear_combination h⟩

/-- **Integers represented by a square plus three times a square.** A positive integer $n$
is $x^2+3y^2$ for integers $x,y$ if and only if every prime congruent to $2$ modulo $3$
has even exponent in $n$.

Source: S. Charlton, [*Primes of the form $x^2+ny^2$*](https://www.math.uni-hamburg.de/en/personen/charlton/teaching/primes_17/primes.pdf),
§2, Exercise 2.10, p. 17; the composite criterion asked for in part (iv) is derived here. -/
public theorem sq_add_three_mul_sq_rep_iff (n : ℕ) (hn : 0 < n) :
    (∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = (n : ℤ)) ↔
      ∀ p : ℕ, p.Prime → p % 3 = 2 → Even (n.factorization p) :=
  (diagonal_iff n).trans (eisenstein_norm_rep_iff n hn)

/-- **Primes represented by a square plus three times a square.** A prime $p$ is $x^2+3y^2$
for integers $x,y$ if and only if $p=3$ or $p\equiv1\pmod3$.

Source: S. Charlton, [*Primes of the form $x^2+ny^2$*](https://www.math.uni-hamburg.de/en/personen/charlton/teaching/primes_17/primes.pdf),
§1, p. 5, and §2, Exercise 2.10(i)–(iii), p. 17. -/
public theorem prime_sq_add_three_mul_sq_rep_iff (p : ℕ) (hp : p.Prime) :
    (∃ x y : ℤ, x ^ 2 + 3 * y ^ 2 = (p : ℤ)) ↔ p = 3 ∨ p % 3 = 1 :=
  (diagonal_iff p).trans (prime_eisenstein_norm_rep_iff p hp)

end MetaMathlibExt
