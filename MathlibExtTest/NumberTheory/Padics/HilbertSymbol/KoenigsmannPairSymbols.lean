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

/-- $17 \equiv 1 \pmod{8\mathbb{Z}_{(2)}}$: $|17 - 1|_2 = 1/16 \le 1/8$. -/
theorem hp8 : Rat.ModEightTwoAdic (p₁₇ : ℚ) 1 := by
  unfold Rat.ModEightTwoAdic
  push_cast
  have h : ((p₁₇ : ℚ) - 1) = ((2 : ℕ) : ℚ) ^ (4 : ℕ) := by norm_num
  rw [h, padicNorm.eq_zpow_of_ne_zero (by norm_num), padicValRat.pow,
    padicValRat.self (by norm_num)]
  norm_num

/-- $3 \equiv 3 \pmod{8\mathbb{Z}_{(2)}}$: $|3 - 3|_2 = 0 \le 1/8$. -/
theorem hq8 : Rat.ModEightTwoAdic (q₃ : ℚ) 3 := by
  unfold Rat.ModEightTwoAdic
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

/-- $\mathbb{P}(17) \subseteq \mathbb{P}^{[1]}(17)$: every prime with $v_r(17)$ odd is
$\equiv 1 \pmod 8$. -/
theorem hp : Rat.oddValuationPrimes (p₁₇ : ℚ) ⊆ Rat.oddValuationPrimesMod 1 (p₁₇ : ℚ) := by
  rintro ⟨r, hr⟩ h
  refine ⟨h, ?_⟩
  have h0 : Odd (padicValRat r (p₁₇ : ℚ)) := h
  have h' : Odd (padicValRat r ((17 : ℕ) : ℚ)) := by simpa using h0
  show r % 8 = 1 % 8
  rw [eq_of_odd_padicValRat hr (by decide) h']

/-- $\mathbb{P}(3) \subseteq \mathbb{P}^{[1]}(3) \cup \mathbb{P}^{[3]}(3)$: every prime with
$v_r(3)$ odd is $\equiv 1$ or $3 \pmod 8$. -/
theorem hq : Rat.oddValuationPrimes (q₃ : ℚ) ⊆
    Rat.oddValuationPrimesMod 1 (q₃ : ℚ) ∪ Rat.oddValuationPrimesMod 3 (q₃ : ℚ) := by
  rintro ⟨r, hr⟩ h
  have h0 : Odd (padicValRat r (q₃ : ℚ)) := h
  have h' : Odd (padicValRat r ((3 : ℕ) : ℚ)) := by simpa using h0
  obtain rfl := eq_of_odd_padicValRat hr (by decide) h'
  exact Or.inr ⟨h, rfl⟩

/-- $15/2 \in 3\mathbb{Z}_{(3)}$, the radical attached to $\mathbb{P}^{[3]}(3) = \{3\}$. -/
theorem hj : (15 / 2 : ℚ) ∈ Rat.idealAtPrimes (Rat.oddValuationPrimesMod 3 (q₃ : ℚ)) := by
  rintro ⟨r, hr⟩ ⟨hodd, -⟩
  have : Fact r.Prime := ⟨hr⟩
  have h0 : Odd (padicValRat r (q₃ : ℚ)) := hodd
  have h' : Odd (padicValRat r ((3 : ℕ) : ℚ)) := by simpa using h0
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

/-- $17 \equiv 1 \pmod{8\mathbb{Z}_{(2)}}$ in the form $17 = 1 + 8x$ with $x$ of odd denominator. -/
example : ∃ x : ℚ, Odd x.den ∧ (p₁₇ : ℚ) = 1 + 8 * x := by
  simpa using Rat.exists_odd_den_eq_add_eight_mul hp8

/-- An odd prime where $(34, 3)_\ell = -1$ is $\equiv 1, 3 \pmod 8$ and not in
$\mathbb{P}^{[3]}(3)$. -/
example {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (h : padicHilbertSymbol ℓ
      (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom (Units.mk0 2 two_ne_zero * p₁₇))
      (Units.map (Rat.castHom ℚ_[ℓ]).toMonoidHom q₃) = -1) :
    (ℓ % 8 = 1 ∨ ℓ % 8 = 3) ∧ (⟨ℓ, Fact.out⟩ : Nat.Primes) ∉ Rat.oddValuationPrimesMod 3 (q₃ : ℚ) :=
  Rat.mod_eight_of_padicHilbertSymbol_two_mul_eq_neg_one hp hq hpj hj hℓ2 h

/-- Some odd prime ramifies in both $H_{-34,3}$ and $H_{34,3}$. -/
example : ∃ ℓ : Nat.Primes, (ℓ : ℕ) ≠ 2 ∧
    ℓ ∈ Rat.quaternionRamifiedPrimes (-2 * p₁₇) q₃ ∩ Rat.quaternionRamifiedPrimes (2 * p₁₇) q₃ :=
  Rat.exists_odd_prime_mem_quaternionRamifiedPrimes_inter (by norm_num) hp8 hq8 hp hq hpj hj

#check @Rat.exists_odd_den_eq_add_eight_mul
#check @Rat.mod_eight_of_padicHilbertSymbol_two_mul_eq_neg_one
#check @Rat.exists_odd_prime_mem_quaternionRamifiedPrimes_inter

end KoenigsmannPairSymbolsTest
