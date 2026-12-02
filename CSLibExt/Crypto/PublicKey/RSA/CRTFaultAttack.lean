/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.RSA

/-!
# Fault attack on RSA-CRT signing

Let a textbook RSA key (`Cslib.Crypto.PublicKey.RSA.Key`) have distinct primes `p` and `q`,
modulus `N = p * q`, and exponents `e` and `d` with `e * d ≡ 1` modulo `p - 1` and modulo `q - 1`
(as when `e * d ≡ 1` modulo `φ(N)`, `Key.ofTotient`), and let `u` be an integer with
`q * u ≡ 1 [ZMOD p]`. RSA-CRT signs an integer `h` by computing the halves
`x_p = h ^ (d % (p - 1)) % p` and `x_q = h ^ (d % (q - 1)) % q` and recombining them by Garner's
formula `σ = x_q + q * ((u * (x_p - x_q)) % p)` (`Key.garner`); here `%` is the least nonnegative
residue.

`Key.crt_fault_attack` proves, for odd `p` and `q` and every integer `h`:

* the recombined `σ` represents the RSA-CRT decryption `Key.crtDecrypt` of `h`, as a residue
  modulo `N`, with the exponents `d % (p - 1)` and `d % (q - 1)`, and `σ = h ^ d % N`;
* if a fault corrupts only the half modulo `p`, so that the halves are integers `x_p` and `x_q`
  with `x_q ≡ h ^ d [ZMOD q]` but not `x_p ≡ h ^ d [ZMOD p]`, then their recombination `σ`
  satisfies `Int.gcd (σ ^ e - h) N = q`.

So one faulty signature of a known message factors the modulus. The message `h` need not be
coprime to `N`. The second claim does not need `p` and `q` to be odd
(`Key.gcd_garner_pow_sub_eq_q`), but the first does: for `p = 2`, `d % (p - 1) = 0`, so `x_p = 1`
for every `h`, while `h ^ d` is even for even `h`.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Section 16.4.3.
* D. Boneh, R. A. DeMillo and R. J. Lipton, *On the Importance of Eliminating Errors in
  Cryptographic Computations*, Journal of Cryptology 14 (2001), 101–119, Section 2.2; an expanded
  version of their EUROCRYPT 1997 paper *On the Importance of Checking Cryptographic Protocols for
  Faults*.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA

namespace Key

variable (key : Key)

-- Garner's recombination of a residue `xp` modulo `p` and a residue `xq` modulo `q`, given an
-- inverse `u` of `q` modulo `p`: the integer `xq + q * ((u * (xp - xq)) % p)`.
def garner (u xp xq : ℤ) : ℤ := xq + key.q * (u * (xp - xq) % key.p)

-- Garner's recombination is congruent to `xp` modulo `p`.
theorem intCast_garner_p {u : ℤ} (hu : key.q * u ≡ 1 [ZMOD key.p]) (xp xq : ℤ) :
    ((key.garner u xp xq : ℤ) : ZMod key.p) = xp := by
  have hu' : (key.q : ZMod key.p) * u = 1 := by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hu
    push_cast at this
    exact this
  rw [garner]
  push_cast [ZMod.intCast_mod]
  linear_combination ((xp : ZMod key.p) - xq) * hu'

-- Garner's recombination is congruent to `xq` modulo `q`.
theorem intCast_garner_q (u xp xq : ℤ) : ((key.garner u xp xq : ℤ) : ZMod key.q) = xq := by
  rw [garner]
  push_cast
  rw [ZMod.natCast_self, zero_mul, add_zero]

-- The fault claim, for every key, with odd primes or not: if `xq ≡ h ^ d` modulo `q` but
-- `xp ≢ h ^ d` modulo `p`, then the recombination `σ` of `xp` and `xq` satisfies
-- `gcd (σ ^ e - h, N) = q`.
theorem gcd_garner_pow_sub_eq_q {u : ℤ} (hu : key.q * u ≡ 1 [ZMOD key.p]) {h xp xq : ℤ}
    (hxq : xq ≡ h ^ key.d [ZMOD key.q]) (hxp : ¬xp ≡ h ^ key.d [ZMOD key.p]) :
    Int.gcd (key.garner u xp xq ^ key.e - h) key.n = key.q := by
  have := Fact.mk key.hp
  have := Fact.mk key.hq
  -- modulo `q`, `σ ^ e ≡ (h ^ d) ^ e ≡ h`
  have hq : (key.q : ℤ) ∣ key.garner u xp xq ^ key.e - h := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [key.intCast_garner_q, (ZMod.intCast_eq_intCast_iff _ _ _).mpr hxq]
    push_cast
    rw [← pow_mul, mul_comm, pow_eq_self_of_modEq key.one_le_ed key.hed_q, sub_self]
  -- modulo `p`, `σ ^ e ≡ h` would give `xp ≡ xp ^ (e * d) ≡ h ^ d`
  have hp : ¬(key.p : ℤ) ∣ key.garner u xp xq ^ key.e - h := by
    intro hdvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    push_cast at hdvd
    rw [key.intCast_garner_p hu, sub_eq_zero] at hdvd
    apply hxp
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    rw [← hdvd, ← pow_mul, pow_eq_self_of_modEq key.one_le_ed key.hed_p]
  rw [Int.gcd_eq_natAbs, Int.natAbs_natCast, n, Nat.Coprime.gcd_mul _ key.coprime,
    Nat.Coprime.gcd_eq_one ((Nat.Prime.coprime_iff_not_dvd key.hp).mpr
      (fun hd ↦ hp (Int.natCast_dvd.mpr hd))).symm,
    Nat.gcd_eq_right (Int.natCast_dvd.mp hq), one_mul]

/-- **Fault attack on RSA-CRT signing.** Let $(p, q, e, d)$ be an RSA key with modulus $N = pq$,
so that $p$ and $q$ are distinct primes and $ed \equiv 1$ modulo $p - 1$ and modulo $q - 1$ (as
when $ed \equiv 1 \pmod{\varphi(N)}$). Suppose that $p$ and $q$ are odd, and let $u$ be an integer
with $qu \equiv 1 \pmod p$, an inverse of $q$ modulo $p$. For integers $x_p$ and $x_q$ let
$\sigma(x_p, x_q) = x_q + q\,\bigl(u (x_p - x_q) \bmod p\bigr)$, where $a \bmod m$ is the least
nonnegative residue of $a$ modulo $m$. Let $h$ be an integer, and let
$x_p = h^{d \bmod (p-1)} \bmod p$ and $x_q = h^{d \bmod (q-1)} \bmod q$. Then:

* the residue of $\sigma(x_p, x_q)$ modulo $N$ is the RSA-CRT decryption of the residue of $h$
  modulo $N$ with the exponents $d \bmod (p-1)$ and $d \bmod (q-1)$, and
  $\sigma(x_p, x_q) = h^d \bmod N$;
* for all integers $x_p'$ and $x_q'$ with $x_q' \equiv h^d \pmod q$ and
  $x_p' \not\equiv h^d \pmod p$ (a fault that corrupts only the half modulo $p$), the faulty
  output $\sigma' = \sigma(x_p', x_q')$ satisfies $\gcd(\sigma'^{e} - h, N) = q$.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Section 16.4.3; D. Boneh, R. A. DeMillo and R. J. Lipton, *On the Importance of Eliminating
Errors in Cryptographic Computations*, Journal of Cryptology 14 (2001), 101–119, Section 2.2. -/
theorem crt_fault_attack (hp : 2 < key.p) (hq : 2 < key.q) {u : ℤ}
    (hu : key.q * u ≡ 1 [ZMOD key.p]) (h : ℤ) :
    ((key.garner u (h ^ (key.d % (key.p - 1)) % key.p) (h ^ (key.d % (key.q - 1)) % key.q) :
        ZMod key.n) = key.crtDecrypt (key.d % (key.p - 1)) (key.d % (key.q - 1)) h ∧
      key.garner u (h ^ (key.d % (key.p - 1)) % key.p) (h ^ (key.d % (key.q - 1)) % key.q) =
        h ^ key.d % key.n) ∧
    ∀ xp xq : ℤ, xq ≡ h ^ key.d [ZMOD key.q] → ¬xp ≡ h ^ key.d [ZMOD key.p] →
      Int.gcd (key.garner u xp xq ^ key.e - h) key.n = key.q := by
  refine ⟨?_, fun xp xq hxq hxp ↦ key.gcd_garner_pow_sub_eq_q hu hxq hxp⟩
  set xp := h ^ (key.d % (key.p - 1)) % (key.p : ℤ)
  set xq := h ^ (key.d % (key.q - 1)) % (key.q : ℤ)
  -- the recombination of the correct halves is RSA-CRT decryption
  have hcrt : ((key.garner u xp xq : ℤ) : ZMod key.n) =
      key.crtDecrypt (key.d % (key.p - 1)) (key.d % (key.q - 1)) h := by
    rw [crtDecrypt, RingEquiv.eq_symm_apply, map_intCast, map_intCast]
    ext
    · rw [Prod.fst_intCast, Prod.fst_intCast, key.intCast_garner_p hu, ZMod.intCast_mod,
        Int.cast_pow]
    · rw [Prod.snd_intCast, Prod.snd_intCast, key.intCast_garner_q, ZMod.intCast_mod,
        Int.cast_pow]
  refine ⟨hcrt, ?_⟩
  -- which is `h ^ d` (RSA-CRT decryption is correct) ...
  have hdec : ((key.garner u xp xq : ℤ) : ZMod key.n) = ((h ^ key.d : ℤ) : ZMod key.n) := by
    rw [hcrt, key.crtDecrypt_eq (one_le_mod hp key.hed_p) (one_le_mod hq key.hed_q)
      (Nat.mod_modEq _ _) (Nat.mod_modEq _ _), decrypt, Int.cast_pow]
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ _).mp hdec
  unfold Int.ModEq at hmod
  -- ... and lies in `[0, N)`
  have hp0 : (0 : ℤ) < key.p := by exact_mod_cast key.hp.pos
  have hq0 : (0 : ℤ) < key.q := by exact_mod_cast key.hq.pos
  have hxq0 : 0 ≤ xq := Int.emod_nonneg _ hq0.ne'
  have hxq1 : xq < key.q := Int.emod_lt_of_pos _ hq0
  have ht0 : 0 ≤ u * (xp - xq) % key.p := Int.emod_nonneg _ hp0.ne'
  have ht1 : u * (xp - xq) % key.p < key.p := Int.emod_lt_of_pos _ hp0
  have hle : (key.q : ℤ) * (u * (xp - xq) % key.p + 1) ≤ key.q * key.p :=
    mul_le_mul_of_nonneg_left (by omega) hq0.le
  have hn : ((key.n : ℕ) : ℤ) = key.p * key.q := by rw [n, Nat.cast_mul]
  rw [← hmod, Int.emod_eq_of_lt (by rw [garner]; positivity) (by rw [garner, hn]; linarith)]

end Key

end Cslib.Crypto.PublicKey.RSA
