/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA

/-!
# RSA moduli sharing a prime are factored by their gcd

Let two textbook RSA keys (`Cslib.Crypto.PublicKey.RSA.Key`) have moduli `N₁ = p * q₁` and
`N₂ = p * q₂` for primes `p`, `q₁` and `q₂` with `q₁ ≠ q₂`. Then `Nat.gcd N₁ N₂ = p`, and dividing
each modulus by this gcd gives `q₁` and `q₂` (`Key.gcd_n_eq_of_shared_prime`). So one gcd of the
two moduli factors both of them. The conclusion involves only the moduli, which are part of the
public keys. The hypotheses ask nothing about which of a key's two primes is `p`: they name only
the products `N₁` and `N₂`, so they cover either order of each key's primes.

The hypothesis `q₁ ≠ q₂` cannot be dropped: if `q₁ = q₂`, the two moduli are both `p * q₁`, and
their gcd is `p * q₁`, not `p`.

The source also notes that the gcd is computed efficiently by Euclid's algorithm (Section 3.3);
running time is not treated here.

## References

* N. Heninger, Z. Durumeric, E. Wustrow and J. A. Halderman, *Mining Your Ps and Qs: Detection of
  Widespread Weak Keys in Network Devices*, Proceedings of the 21st USENIX Security Symposium,
  2012, Sections 2.1 and 3.3.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA

/-- **RSA moduli sharing a prime are factored by their gcd.** Let $k_1$ and $k_2$ be RSA keys with
moduli $N_1$ and $N_2$, and suppose that $N_1 = p q_1$ and $N_2 = p q_2$ for primes $p$, $q_1$ and
$q_2$ with $q_1 \ne q_2$. Then $\gcd(N_1, N_2) = p$, $N_1 / \gcd(N_1, N_2) = q_1$ and
$N_2 / \gcd(N_1, N_2) = q_2$, so the gcd of the two moduli factors both of them.

Source: N. Heninger, Z. Durumeric, E. Wustrow and J. A. Halderman, *Mining Your Ps and Qs:
Detection of Widespread Weak Keys in Network Devices*, Proceedings of the 21st USENIX Security
Symposium, 2012, Section 2.1. -/
theorem Key.gcd_n_eq_of_shared_prime {k₁ k₂ : Key} {p q₁ q₂ : ℕ} (hp : p.Prime)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (h₁ : k₁.n = p * q₁) (h₂ : k₂.n = p * q₂)
    (hq : q₁ ≠ q₂) :
    Nat.gcd k₁.n k₂.n = p ∧ k₁.n / Nat.gcd k₁.n k₂.n = q₁ ∧ k₂.n / Nat.gcd k₁.n k₂.n = q₂ := by
  have hgcd : Nat.gcd k₁.n k₂.n = p := by
    rw [h₁, h₂, Nat.gcd_mul_left, ((Nat.coprime_primes hq₁ hq₂).mpr hq).gcd_eq_one, mul_one]
  refine ⟨hgcd, ?_, ?_⟩
  · rw [hgcd, h₁, Nat.mul_div_cancel_left _ hp.pos]
  · rw [hgcd, h₂, Nat.mul_div_cancel_left _ hp.pos]

end Cslib.Crypto.PublicKey.RSA
