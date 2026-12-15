/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber

/-!
# The least Carmichael number

## References

* William Stein, [*Elementary Number Theory: Primes, Congruences, and Secrets*](https://wstein.org/ent/ent.pdf),
  23 January 2017 version, §2.4, p. 37, immediately before Example 2.4.2.
-/

namespace Nat

-- Below 561, the base-2 Fermat test has only one odd composite nonwitness, 341.
private theorem small_base_two (n : Fin 561) :
    2 < n.val → ¬n.val.Prime → n.val % 2 = 1 → 2 ^ (n.val - 1) % n.val = 1 → n.val = 341 := by
  revert n
  decide +kernel

/-- **The least Carmichael number.** The least Carmichael number is $561$.
Here a Carmichael number is a composite integer $n>2$ for which $a^{n-1}\equiv1\pmod n$
whenever $a$ is coprime to $n$. See William Stein, *Elementary Number Theory: Primes,
Congruences, and Secrets*, §2.4, p. 37. -/
public theorem isLeast_isCarmichael : IsLeast {n : ℕ | n.IsCarmichael} 561 := by
  refine ⟨isCarmichael_561, fun n hn ↦ ?_⟩
  change n.IsCarmichael at hn
  by_contra! hsmall
  have hcop := Nat.coprime_two_left.mpr hn.odd
  have h₂ := (probablePrime_iff_modEq n (by decide : 1 ≤ 2)).mp (hn.probablePrime_of_coprime hcop)
  have h₁n : 1 < n := lt_trans (by decide) hn.two_lt
  have hmod : 2 ^ (n - 1) % n = 1 := by simpa [ModEq, Nat.mod_eq_of_lt h₁n] using h₂
  have hn' := small_base_two ⟨n, hsmall⟩ hn.two_lt hn.not_prime (Nat.odd_iff.mp hn.odd) hmod
  change n = 341 at hn'
  subst n
  have h₃ := (probablePrime_iff_modEq 341 (by decide : 1 ≤ 3)).mp
    (hn.probablePrime_of_coprime (by decide : Nat.Coprime 3 341))
  exact (by decide +kernel : ¬(3 ^ (341 - 1) ≡ 1 [MOD 341])) h₃

end Nat
