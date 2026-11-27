/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.HilbertSymbol.KoenigsmannPairSymbols

/-!
# Tests for the Hilbert symbols of Koenigsmann's pairs $(p, q)$

The pair $p = 17$, $q = 3$ satisfies the explicit hypotheses: $17 \equiv 1$ and
$3 \equiv 3 \pmod 8$, the only primes with odd valuation are $17 \equiv 1$ and $3 \equiv 3$, and
$17 = 2 \cdot 1^2 \cdot (1 + 15/2)$ with $|15/2|_3 < 1$.
-/

set_option autoImplicit false

@[expose] public section

namespace KoenigsmannPairSymbolsTest

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- $17$ as a nonzero rational. -/
noncomputable abbrev p₁₇ : ℚˣ := Units.mk0 17 (by norm_num)

/-- $3$ as a nonzero rational. -/
noncomputable abbrev q₃ : ℚˣ := Units.mk0 3 (by norm_num)

/-- $|17 - 1|_2 = 1/16 \le 1/8$. -/
theorem hp8 : padicNorm 2 ((p₁₇ : ℚ) - 1) ≤ 1 / 8 := by
  have h : ((p₁₇ : ℚ) - 1) = ((2 : ℕ) : ℚ) ^ (4 : ℕ) := by norm_num
  rw [h, padicNorm.eq_zpow_of_ne_zero (by norm_num), padicValRat.pow,
    padicValRat.self (by norm_num)]
  norm_num

/-- $|3 - 3|_2 = 0 \le 1/8$. -/
theorem hq8 : padicNorm 2 ((q₃ : ℚ) - 3) ≤ 1 / 8 := by
  norm_num

/-- $v_r(n) = 0$ for $r \nmid n$. -/
theorem padicValRat_natCast_eq_zero {r n : ℕ} [Fact r.Prime] (hn : ¬r ∣ n) :
    padicValRat r (n : ℚ) = 0 := by
  have hn0 : (n : ℚ) ≠ 0 := by
    rintro h
    exact hn (by rw [Nat.cast_eq_zero.1 h]; exact dvd_zero r)
  have h1 := (padicNorm.nat_eq_one_iff (p := r) n).2 hn
  rw [padicNorm.eq_zpow_of_ne_zero hn0] at h1
  have hr1 : (1 : ℚ) < r := by exact_mod_cast (Fact.out : r.Prime).one_lt
  have := zpow_right_injective₀ (zero_lt_one.trans hr1) hr1.ne' (h1.trans (zpow_zero _).symm)
  omega

/-- For a prime $n$, a prime $r$ with $v_r(n)$ odd is $n$. -/
theorem eq_of_odd_padicValRat {r n : ℕ} (hr : r.Prime) (hn : n.Prime)
    (h : Odd (haveI : Fact r.Prime := ⟨hr⟩; padicValRat r (n : ℚ))) : r = n := by
  have : Fact r.Prime := ⟨hr⟩
  by_contra hne
  rw [padicValRat_natCast_eq_zero (fun hd => hne ((Nat.prime_dvd_prime_iff_eq hr hn).1 hd))] at h
  exact absurd h (by decide)

/-- Every prime with $v_r(17)$ odd is $\equiv 1 \pmod 8$. -/
theorem hp : ∀ r : ℕ, r.Prime → Odd (padicValRat r (p₁₇ : ℚ)) → r % 8 = 1 := by
  intro r hr h
  have h' : Odd (padicValRat r ((17 : ℕ) : ℚ)) := by simpa using h
  rw [eq_of_odd_padicValRat hr (by decide) h']

/-- Every prime with $v_r(3)$ odd is $\equiv 1$ or $3 \pmod 8$. -/
theorem hq : ∀ r : ℕ, r.Prime → Odd (padicValRat r (q₃ : ℚ)) → r % 8 = 1 ∨ r % 8 = 3 := by
  intro r hr h
  have h' : Odd (padicValRat r ((3 : ℕ) : ℚ)) := by simpa using h
  rw [eq_of_odd_padicValRat hr (by decide) h']
  decide

/-- $15/2 \in 3\mathbb{Z}_{(3)}$, the radical attached to $\mathbb{P}^{[3]}(3) = \{3\}$. -/
theorem hj : (15 / 2 : ℚ) ∈ Rat.idealAtPrimes
    {r : Nat.Primes | Odd (padicValRat r (q₃ : ℚ)) ∧ (r : ℕ) % 8 = 3} := by
  rintro ⟨r, hr⟩ ⟨hodd, -⟩
  have : Fact r.Prime := ⟨hr⟩
  have h' : Odd (padicValRat r ((3 : ℕ) : ℚ)) := by simpa using hodd
  obtain rfl := eq_of_odd_padicValRat hr (by decide) h'
  show padicNorm 3 (15 / 2 : ℚ) < 1
  have h15 : (15 / 2 : ℚ) = ((3 : ℕ) : ℚ) * ((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by norm_num
  have h3 : padicNorm 3 ((3 : ℕ) : ℚ) = 1 / 3 := by
    rw [padicNorm.padicNorm_p_of_prime]
    norm_num
  rw [h15, padicNorm.div, padicNorm.mul, h3, (padicNorm.nat_eq_one_iff 5).2 (by decide),
    (padicNorm.nat_eq_one_iff 2).2 (by decide)]
  norm_num

/-- $17 = 2 \cdot 1^2 \cdot (1 + 15/2)$. -/
theorem hpj : (p₁₇ : ℚ) = 2 * 1 ^ 2 * (1 + 15 / 2) := by
  norm_num

/-- $(2 \cdot 17, 3)_2 = -1$. -/
example : padicHilbertSymbol 2
    (Units.map (Rat.castHom ℚ_[2]).toMonoidHom (Units.mk0 2 two_ne_zero * p₁₇))
    (Units.map (Rat.castHom ℚ_[2]).toMonoidHom q₃) = -1 :=
  Rat.padicHilbertSymbol_two_two_mul_eq_neg_one hp8 hq8

/-- $(-2 \cdot 17, 3)_2 = 1$. -/
example : padicHilbertSymbol 2
    (Units.map (Rat.castHom ℚ_[2]).toMonoidHom (Units.mk0 (-2) (by norm_num) * p₁₇))
    (Units.map (Rat.castHom ℚ_[2]).toMonoidHom q₃) = 1 :=
  Rat.padicHilbertSymbol_two_neg_two_mul_eq_one hp8 hq8

/-- $(-1, 3)_{17} = 1$, as $17 \equiv 1 \pmod 8$. -/
example : padicHilbertSymbol 17 (Units.map (Rat.castHom ℚ_[17]).toMonoidHom (-1))
    (Units.map (Rat.castHom ℚ_[17]).toMonoidHom q₃) = 1 :=
  Rat.padicHilbertSymbol_neg_one_eq_one q₃ (Or.inl (by decide)) (Or.inl (by decide))

/-- An odd prime where $(34, 3)_\ell = -1$ is $\equiv 1, 3 \pmod 8$ and not in
$\mathbb{P}^{[3]}(3)$. -/
example {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (h : padicHilbertSymbol ℓ
      (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (Units.mk0 2 two_ne_zero * p₁₇))
      (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom q₃) = -1) :
    (ℓ % 8 = 1 ∨ ℓ % 8 = 3) ∧ ¬(Odd (padicValRat ℓ (q₃ : ℚ)) ∧ ℓ % 8 = 3) :=
  Rat.mod_eight_of_padicHilbertSymbol_two_mul_eq_neg_one hp hq hpj hj hℓ2 h

/-- Some odd prime ramifies in both $H_{-34,3}$ and $H_{34,3}$. -/
example : ∃ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 2 ∧
    ℓ ∈ Rat.quaternionRamifiedPrimes (-2 * p₁₇) q₃ ∩ Rat.quaternionRamifiedPrimes (2 * p₁₇) q₃ :=
  Rat.exists_odd_prime_mem_quaternionRamifiedPrimes_inter (by norm_num) hp8 hq8 hp hq hpj hj

#check @Rat.padicHilbertSymbol_two_two_mul_eq_neg_one
#check @Rat.padicHilbertSymbol_two_neg_two_mul_eq_one
#check @Rat.padicHilbertSymbol_neg_one_eq_one
#check @Rat.mod_eight_of_padicHilbertSymbol_two_mul_eq_neg_one
#check @Rat.exists_odd_prime_mem_quaternionRamifiedPrimes_inter

end KoenigsmannPairSymbolsTest
