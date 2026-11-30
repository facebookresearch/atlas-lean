/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.IntegralitySets
public import MathlibExt.NumberTheory.Rat.QuaternionicSemilocalRings

/-!
# Poonen's sets $T_{a,b}$ are semilocal rings, and their intersection is $\mathbb{Z}$

For $a, b \in \mathbb{Q}^\times$, B. Poonen's set $T_{a,b} = S_{a,b} + S_{a,b} + \{0, \dots, 2309\}$
is `Rat.integralitySet a b`. This file proves two lemmas of B. Poonen, "Characterizing integers
among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682:

* `Rat.integralitySet_eq_integralAtPrimes` (Lemma 2.5): if $a > 0$ or $b > 0$, then
  $T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$;
* `Rat.iInter_integralitySet_eq_range_intCast` (Lemma 2.7):
  $\bigcap_{a, b \in \mathbb{Q}_{>0}} T_{a,b} = \mathbb{Z}$.

J. Koenigsmann's Proposition 6 (`Rat.reducedTraceSet_add_reducedTraceSet`), which already gives
$S_{a,b} + S_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$ when $a > 0$ or $b > 0$,
replaces Poonen's argument for Lemma 2.5 through the Chinese remainder theorem, the sets $U_p$ and
his Lemma 2.3; the shift by $n \in \{0, \dots, 2309\}$ is then not needed.
-/

set_option autoImplicit false

public section

namespace Rat

open QuaternionAlgebra

open scoped Pointwise

/-- **Poonen's Lemma 2.5.** Let $a, b \in \mathbb{Q}^\times$ with $a > 0$ or $b > 0$. Then
$T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$, with $T_{a,b}$ = `Rat.integralitySet a b`
and the intersection `Rat.integralAtPrimes (Rat.quaternionRamifiedPrimes a b)`.

The proof does not follow Poonen's: J. Koenigsmann's Proposition 6
(`Rat.reducedTraceSet_add_reducedTraceSet`) replaces his argument through the Chinese remainder
theorem, the sets $U_p$ and his Lemma 2.3. As $\infty \notin \Delta_{a,b}$, Proposition 6 says
$S_{a,b} + S_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$. This gives $\supseteq$ with
$n = 0$, and $\subseteq$ because the intersection is a ring containing the integers.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, Lemma 2.5, p. 3 of the author's version with the
corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "If
$a, b \in \mathbb{Q}^\times$ and either $a > 0$ or $b > 0$, then
$T_{a,b} = \bigcap_{p \in \Delta_{a,b}} \mathbb{Z}_{(p)}$." -/
theorem integralitySet_eq_integralAtPrimes {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : 0 < a ∨ 0 < b) :
    integralitySet a b = integralAtPrimes (quaternionRamifiedPrimes a b) := by
  have hT : reducedTraceSet ℚ a b + reducedTraceSet ℚ a b =
      integralAtPrimes (quaternionRamifiedPrimes a b) := by
    rw [reducedTraceSet_add_reducedTraceSet ha hb, Set.inter_eq_left]
    intro t _ h
    rcases hab with h' | h'
    · exact absurd h.1 h'.not_gt
    · exact absurd h.2 h'.not_gt
  ext t
  constructor
  · rintro ⟨s, hs, s', hs', n, -, rfl⟩
    have h : s + s' ∈ integralAtPrimes (quaternionRamifiedPrimes a b) :=
      hT ▸ Set.add_mem_add hs hs'
    exact (integralAtPrimesSubring _).add_mem h
      (by exact_mod_cast intCast_mem_integralAtPrimes (quaternionRamifiedPrimes a b) n)
  · intro ht
    obtain ⟨s, hs, s', hs', rfl⟩ := Set.mem_add.1 (hT ▸ ht)
    exact ⟨s, hs, s', hs', 0, by simp, by simp⟩

-- Every prime ramifies in some `H_{a,b}` with `a, b > 0`: `(7, 7)` at `2`, and `(p, b)` at an
-- odd prime `p`, with `b` a positive integer that is not a square modulo `p`.
private theorem exists_pos_mem_quaternionRamifiedPrimes (p : Nat.Primes) :
    ∃ a b : ℚ, 0 < a ∧ 0 < b ∧ p ∈ quaternionRamifiedPrimes a b := by
  by_cases hp : (p : ℕ) = 2
  · obtain rfl : p = (⟨2, Nat.prime_two⟩ : Nat.Primes) := Subtype.ext hp
    refine ⟨7, 7, by norm_num, by norm_num, ?_⟩
    -- `7 · (1/7)² · 105 = 15` with `105 ≡ 1 (mod 8)`, and `(15, 15)` is in the table
    exact (two_mem_quaternionRamifiedPrimes_iff (by norm_num) (by norm_num)).2
      ⟨15, 15, by simp [quaternionTwoNonsplitPairs], 1 / 7, 1 / 7, by norm_num, by norm_num,
      105, 105, by decide, by decide, Or.inl ⟨by norm_num, by norm_num⟩⟩
  · have : Fact (p : ℕ).Prime := ⟨p.2⟩
    obtain ⟨c, hc⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hc ⟨0, by simp⟩
    have hcp : ¬((p : ℕ) : ℤ) ∣ (c.val : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      exact Nat.not_dvd_of_pos_of_lt (ZMod.val_pos.2 hc0) (ZMod.val_lt c)
    have hc' : (0 : ℚ) < c.val := by exact_mod_cast ZMod.val_pos.2 hc0
    refine ⟨p, c.val, by exact_mod_cast p.2.pos, hc', ?_⟩
    have hres := residueUnitPart_pow_mul_intCast (p := p) (k := 0) hcp
    have hval := padicValRat_pow_mul_intCast (p := p) (k := 0) hcp
    simp only [pow_zero, one_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Nat.cast_zero]
      at hres hval
    rw [mem_quaternionRamifiedPrimes_iff_of_ne_two (by exact_mod_cast p.2.ne_zero) hc'.ne' p hp,
      padicValRat.self p.2.one_lt, hval, hres]
    exact Or.inl ⟨odd_one, Even.zero, hc⟩

-- A rational number integral at every prime is an integer.
private theorem den_eq_one_of_forall_padicNorm_le_one {t : ℚ}
    (h : ∀ p : Nat.Primes, padicNorm (p : ℕ) t ≤ 1) : t.den = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact p.Prime := ⟨hp⟩
  have ht : t ≠ 0 := by
    rintro rfl
    exact hne rfl
  have hnum : ¬(p : ℤ) ∣ t.num := by
    intro hdvd
    have := Nat.Coprime.coprime_dvd_left (Int.natAbs_dvd_natAbs.2 hdvd) t.reduced
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (by simpa using this) hpd)
  have hv : padicValRat p t < 0 := by
    rw [padicValRat.eq_1, padicValInt.eq_zero_of_not_dvd hnum]
    have := one_le_multiplicity_of_dvd t.den_ne_zero hpd
    omega
  have h1 : padicNorm p t ≤ 1 := h ⟨p, hp⟩
  rw [padicNorm.eq_zpow_of_ne_zero ht] at h1
  exact absurd h1 (not_le.2 (one_lt_zpow₀ (by exact_mod_cast hp.one_lt) (by omega)))

/-- **Poonen's Lemma 2.7.** The intersection of the sets $T_{a,b}$ = `Rat.integralitySet a b` over
all positive rationals $a$ and $b$ is $\mathbb{Z}$.

The proof is Poonen's: by Lemma 2.5 (`Rat.integralitySet_eq_integralAtPrimes`) each $T_{a,b}$ with
$a, b > 0$ contains $\mathbb{Z}$, and every prime $p$ ramifies in some $H_{a,b}$ with $a, b > 0$:
$a = b = 7$ for $p = 2$ (`Rat.two_mem_quaternionRamifiedPrimes_iff`, with
$7 \cdot (1/7)^2 \cdot 105 = 15$ and the pair $(15, 15)$), and $a = p$ with $b$ a positive integer
that is not a square modulo $p$ for odd $p$ (`Rat.mem_quaternionRamifiedPrimes_iff_of_ne_two`). So
an element of the intersection lies in $\mathbb{Z}_{(p)}$ for every prime $p$.

Source: B. Poonen, "Characterizing integers among rational numbers with a universal-existential
formula", Amer. J. Math. 131 (2009), 675–682, Lemma 2.7 and its proof, p. 4 of the author's version
with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "We have
$\bigcap_{a,b \in \mathbb{Q}_{>0}} T_{a,b} = \mathbb{Z}$", and "By Lemma 2.5, it suffices to show
that for each $p \in \mathcal{P}$ there exist $a, b \in \mathbb{Q}_{>0}$ such that $H_{a,b}$ is
ramified at $p$. If $p = 2$, take $a = b = 7$. If $p > 2$, take $a = p$ and choose
$b \in \mathbb{Z}_{>0}$ with $\operatorname{red}_p(b) \in \mathbb{F}_p^\times -
\mathbb{F}_p^{\times 2}$." -/
theorem iInter_integralitySet_eq_range_intCast :
    ⋂ (a : ℚ) (_ : 0 < a) (b : ℚ) (_ : 0 < b), integralitySet a b =
      Set.range ((↑) : ℤ → ℚ) := by
  ext t
  simp only [Set.mem_iInter]
  constructor
  · intro h
    refine ⟨t.num, Rat.intCast_num_of_den_eq_one (den_eq_one_of_forall_padicNorm_le_one ?_)⟩
    intro p
    obtain ⟨a, b, ha, hb, hp⟩ := exists_pos_mem_quaternionRamifiedPrimes p
    have ht := h a ha b hb
    rw [integralitySet_eq_integralAtPrimes ha.ne' hb.ne' (Or.inl ha)] at ht
    exact ht p hp
  · rintro ⟨n, rfl⟩ a ha b hb
    rw [integralitySet_eq_integralAtPrimes ha.ne' hb.ne' (Or.inl ha)]
    exact intCast_mem_integralAtPrimes _ n

end Rat
