/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Games
public import CSLibExt.Crypto.PublicKey.CompositeResiduosity
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Paillier encryption

For a positive modulus $N$, Paillier encryption of a message $m \in \mathbb{Z}_N$ with a unit
$r$ modulo $N^2$ is the unit $(1 + N)^m r^N$ modulo $N^2$, and decryption with the secret key
$\varphi(N)$ raises the ciphertext to the power $\varphi(N)$, which leaves
$(1 + N)^{m \varphi(N)} = 1 + m \varphi(N) N$, reads off $m \varphi(N)$ modulo $N$ and divides by
$\varphi(N)$ modulo $N$.

## Main definitions

* `onePlusN`: the unit $1 + N$ modulo $N^2$.
* `encrypt` and `decrypt`: encryption with prescribed coins, and decryption with a secret key.
* `scheme`: the scheme as a framework `PKEScheme`, for the fixed modulus $N$, with public key $N$
  and secret key $\varphi(N)$.

## Main statements

* `val_onePlusN_pow`: $(1 + N)^a = 1 + aN$ modulo $N^2$.
* `decrypt_encrypt` and `scheme_correct`: decryption inverts encryption when
  $\gcd(N, \varphi(N)) = 1$.
* `coprime_totient_of_prime_mul_prime`: a product of two distinct odd primes of the same bit
  length is coprime to its totient, so `scheme_correct_of_prime_mul_prime` covers the moduli of
  the DCR assumption.
* `enc_eq_map_dcrChallenge`: an encryption of $m$ is $(1 + N)^m$ times a sample of the residue
  world of the DCR challenge.

## Implementation notes

The message and ciphertext types depend on the modulus, so the scheme fixes $N$, as
`GoldwasserMicali.scheme` does, and its key generation returns the public key $N$ and the secret
key $\varphi(N)$. Encryption reads the modulus from the parameter rather than from its public-key
argument. Decryption subtracts one from the representative in $\{0, \dots, N^2 - 1\}$ and divides
by $N$ in the natural numbers; the inverse of $\varphi(N)$ modulo $N$ is `ZMod`'s inverse, which is
a true inverse when $\gcd(N, \varphi(N)) = 1$.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercises 11.12 and 11.13,
  p. 462)][boneh2023graduate]
* [P. Paillier, *Public-Key Cryptosystems Based on Composite Degree Residuosity
  Classes*][paillier1999public] (not read)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Crypto.PublicKey.Paillier

open Cslib.Crypto.Framework
open Cslib.Crypto.PublicKey.CompositeResiduosity (dcrChallenge)
open Cslib.Probability.PMF (uniformOfFintype)

variable (N : ℕ+)

-- The square of the modulus vanishes modulo its square.
private theorem natCast_sq_eq_zero : ((N : ℕ) : ZMod ((N : ℕ) ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- **The unit $1 + N$ modulo $N^2$.** For a positive integer $N$, the residue $1 + N$ modulo
$N^2$ is a unit, with inverse $1 - N$, since $(1 + N)(1 - N) = 1 - N^2$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13,
p. 462, the element $g = [n + 1]_{n^2}$)][boneh2023graduate]. -/
def onePlusN : (ZMod ((N : ℕ) ^ 2))ˣ where
  val := 1 + ((N : ℕ) : ZMod ((N : ℕ) ^ 2))
  inv := 1 - ((N : ℕ) : ZMod ((N : ℕ) ^ 2))
  val_inv := by linear_combination (-1 : ZMod ((N : ℕ) ^ 2)) * natCast_sq_eq_zero N
  inv_val := by linear_combination (-1 : ZMod ((N : ℕ) ^ 2)) * natCast_sq_eq_zero N

/-- **Powers of $1 + N$ modulo $N^2$.** For a positive integer $N$ and a natural number $a$,
$(1 + N)^a = 1 + aN$ modulo $N^2$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.12,
p. 462)][boneh2023graduate]. -/
theorem val_onePlusN_pow (a : ℕ) :
    ((onePlusN N ^ a : (ZMod ((N : ℕ) ^ 2))ˣ) : ZMod ((N : ℕ) ^ 2)) =
      1 + (a : ZMod ((N : ℕ) ^ 2)) * ((N : ℕ) : ZMod ((N : ℕ) ^ 2)) := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (onePlusN N) k, Units.val_mul, ih]
    change (1 + (k : ZMod ((N : ℕ) ^ 2)) * ((N : ℕ) : ZMod ((N : ℕ) ^ 2))) *
      (1 + ((N : ℕ) : ZMod ((N : ℕ) ^ 2))) = _
    push_cast
    linear_combination (k : ZMod ((N : ℕ) ^ 2)) * natCast_sq_eq_zero N

/-- **Paillier encryption with prescribed coins.** For a positive integer $N$, a message
$m \in \mathbb{Z}_N$ and a unit $r$ modulo $N^2$, the ciphertext is the unit
$(1 + N)^m r^N$ modulo $N^2$, where the exponent $m$ is read as its representative in
$\{0, \dots, N - 1\}$.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13,
p. 462)][boneh2023graduate]. -/
def encrypt (m : ZMod N) (r : (ZMod ((N : ℕ) ^ 2))ˣ) : (ZMod ((N : ℕ) ^ 2))ˣ :=
  onePlusN N ^ m.val * r ^ (N : ℕ)

/-- **Paillier decryption.** For a positive integer $N$, a secret key $\varphi \in \mathbb{N}$
and a unit $c$ modulo $N^2$, let $x \in \{0, \dots, N^2 - 1\}$ represent $c^{\varphi}$ modulo
$N^2$. Decryption returns $\lfloor (x - 1)/N \rfloor \cdot \varphi^{-1}$ in $\mathbb{Z}_N$, where
$x - 1$ is truncated at zero and $\varphi^{-1}$ is the inverse of $\varphi$ modulo $N$ when
$\gcd(N, \varphi) = 1$ (and $0$ by convention when $N \ge 2$ and $\varphi$ is not invertible
modulo $N$). With $\varphi = \varphi(N)$, this is
$m = \frac{(c^{\varphi(N)} \bmod N^2) - 1}{N} \cdot \varphi(N)^{-1} \bmod N$.

Source: derived here, for the decryption that Boneh and Shoup leave as an exercise:
[D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13(a),
p. 462, stated there with the secret key $(p - 1)(q - 1)/2$)][boneh2023graduate]. -/
def decrypt (φ : ℕ) (c : (ZMod ((N : ℕ) ^ 2))ˣ) : ZMod N :=
  (((((c ^ φ : (ZMod ((N : ℕ) ^ 2))ˣ) : ZMod ((N : ℕ) ^ 2)).val - 1) / (N : ℕ) : ℕ) : ZMod N) *
    (φ : ZMod N)⁻¹

/-- **Paillier encryption.** Fix a positive integer $N$, the public key, with secret key
$\varphi(N)$, Euler's totient of $N$. The message space is $\mathbb{Z}_N$ and the ciphertext space
the units modulo $N^2$. Key generation returns $(N, \varphi(N))$. Encryption of
$m \in \mathbb{Z}_N$ draws a uniform unit $r$ modulo $N^2$ and returns $c = (1 + N)^m r^N$, with
the exponent $m$ read in $\{0, \dots, N - 1\}$. Decryption of $c$ with the secret key $\varphi$
returns $\frac{(c^{\varphi} \bmod N^2) - 1}{N} \cdot \varphi^{-1} \bmod N$, with the conventions of
`decrypt`. When $N = pq$ for distinct odd primes $p$ and $q$ of the same bit length, as in the
DCR assumption, $\gcd(N, \varphi(N)) = 1$, and decryption returns the encrypted message.

Source: [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography* (Exercise 11.13,
p. 462, stated there with the secret key $(p - 1)(q - 1)/2$ and key generation from two random
primes)][boneh2023graduate]. -/
noncomputable def scheme : PKEScheme (ZMod N) ℕ+ ℕ (ZMod ((N : ℕ) ^ 2))ˣ where
  gen := PMF.pure (N, (N : ℕ).totient)
  enc _ m := (uniformOfFintype (ZMod ((N : ℕ) ^ 2))ˣ).map (encrypt N m)
  dec φ c := some (decrypt N φ c)

-- The totient of a square: `φ(N²) = φ(N) · N`.
private theorem totient_sq : ((N : ℕ) ^ 2).totient = (N : ℕ).totient * N := by
  have h := Nat.totient_gcd_mul_totient_mul (N : ℕ) N
  rw [Nat.gcd_self] at h
  have hpos : 0 < (N : ℕ).totient := Nat.totient_pos.2 N.pos
  rw [sq]
  exact Nat.eq_of_mul_eq_mul_left hpos (by rw [h]; ring)

-- Raising to the power `N φ(N)` kills every unit modulo `N²`.
private theorem pow_mul_totient (r : (ZMod ((N : ℕ) ^ 2))ˣ) :
    r ^ ((N : ℕ) * (N : ℕ).totient) = 1 := by
  rw [mul_comm, ← totient_sq]
  exact ZMod.pow_totient r

-- The representative of `1 + kN` modulo `N²` is `1 + (k mod N) N`, for `N ≥ 2`.
private theorem val_one_add_mul (hN : 2 ≤ (N : ℕ)) (k : ℕ) :
    (1 + (k : ZMod ((N : ℕ) ^ 2)) * ((N : ℕ) : ZMod ((N : ℕ) ^ 2))).val =
      1 + k % (N : ℕ) * (N : ℕ) := by
  have hcast : (1 + (k : ZMod ((N : ℕ) ^ 2)) * ((N : ℕ) : ZMod ((N : ℕ) ^ 2))) =
      ((1 + k * (N : ℕ) : ℕ) : ZMod ((N : ℕ) ^ 2)) := by
    push_cast; ring
  rw [hcast, ZMod.val_natCast]
  have hk : k = k % (N : ℕ) + (N : ℕ) * (k / (N : ℕ)) := (Nat.mod_add_div k N).symm
  have hlt : 1 + k % (N : ℕ) * (N : ℕ) < (N : ℕ) ^ 2 := by
    have := Nat.mod_lt k N.pos
    nlinarith
  calc (1 + k * (N : ℕ)) % (N : ℕ) ^ 2 =
        (1 + k % (N : ℕ) * (N : ℕ) + (N : ℕ) ^ 2 * (k / (N : ℕ))) % (N : ℕ) ^ 2 := by
        congr 1
        conv_lhs => rw [hk]
        ring
    _ = 1 + k % (N : ℕ) * (N : ℕ) := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- **Paillier decryption inverts encryption.** For a positive integer $N$ with
$\gcd(N, \varphi(N)) = 1$, every message $m \in \mathbb{Z}_N$ and every unit $r$ modulo $N^2$,
decrypting $(1 + N)^m r^N$ with the secret key $\varphi(N)$ returns $m$: raising to the power
$\varphi(N)$ gives $(1 + N)^{m \varphi(N)} = 1 + m \varphi(N) N$, since $r^{N \varphi(N)} = 1$.

Source: derived here, for [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 11.13(a), p. 462, stated there with the secret key
$(p - 1)(q - 1)/2$)][boneh2023graduate]. -/
theorem decrypt_encrypt (hN : Nat.Coprime (N : ℕ) (N : ℕ).totient) (m : ZMod N)
    (r : (ZMod ((N : ℕ) ^ 2))ˣ) : decrypt N (N : ℕ).totient (encrypt N m r) = m := by
  rcases Nat.lt_or_ge (N : ℕ) 2 with h1 | h2
  · have hN1 : (N : ℕ) = 1 := by have := N.pos; omega
    have : Subsingleton (ZMod (N : ℕ)) := by rw [hN1]; infer_instance
    exact Subsingleton.elim _ _
  have hc : ((encrypt N m r ^ (N : ℕ).totient : (ZMod ((N : ℕ) ^ 2))ˣ) : ZMod ((N : ℕ) ^ 2)) =
      1 + ((m.val * (N : ℕ).totient : ℕ) : ZMod ((N : ℕ) ^ 2)) *
        ((N : ℕ) : ZMod ((N : ℕ) ^ 2)) := by
    rw [encrypt, mul_pow, ← pow_mul, ← pow_mul, pow_mul_totient, mul_one, val_onePlusN_pow]
  rw [decrypt, hc, val_one_add_mul N h2, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ N.pos,
    ZMod.natCast_mod]
  have hNe : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.coe_mul_inv_eq_one _ hN.symm, mul_one]

/-- **Correctness of Paillier encryption.** For a positive integer $N$ with
$\gcd(N, \varphi(N)) = 1$, Paillier encryption with public key $N$ and secret key $\varphi(N)$ is
perfectly correct: for the generated key pair, every message $m \in \mathbb{Z}_N$ and every
ciphertext $c$ that encryption of $m$ outputs with positive probability, decryption of $c$
returns $m$.

Source: derived here, for [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 11.13(a), p. 462)][boneh2023graduate]. -/
theorem scheme_correct (hN : Nat.Coprime (N : ℕ) (N : ℕ).totient) : (scheme N).Correct := by
  intro kp hkp m c hc
  rw [scheme, PMF.support_pure, Set.mem_singleton_iff] at hkp
  subst hkp
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  exact congrArg some (decrypt_encrypt N hN m r)

/-- **Products of two distinct odd primes of the same bit length are coprime to their
totient.** Let $p \ne q$ be odd primes whose binary representations have the same length. Then
$\gcd(pq, \varphi(pq)) = 1$, where $\varphi(pq) = (p - 1)(q - 1)$.

Source: derived here. -/
theorem coprime_totient_of_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpo : Odd p) (hqo : Odd q) (hsize : p.size = q.size) :
    Nat.Coprime (p * q) (p * q).totient := by
  have key : ∀ {a b : ℕ}, a.Prime → b.Prime → Odd a → Odd b → a.size = b.size → ¬ a ∣ b - 1 := by
    intro a b ha hb hao hbo hs hdvd
    have hapos : 0 < a.size := Nat.size_pos.2 ha.pos
    have ha_ge : 2 ^ (a.size - 1) ≤ a := Nat.lt_size.1 (by omega)
    have hb_lt : b < 2 * a := by
      have h := Nat.lt_size_self b
      rw [← hs] at h
      calc b < 2 ^ a.size := h
        _ = 2 * 2 ^ (a.size - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ 2 * a := by omega
    have hb2 := hb.two_le
    obtain ⟨t, ht⟩ := hdvd
    rcases t with _ | _ | t
    · simp at ht; omega
    · obtain ⟨x, hx⟩ := hao
      obtain ⟨y, hy⟩ := hbo
      simp at ht
      omega
    · have h2 : a * (t + 1 + 1) = a * t + 2 * a := by ring
      rw [h2] at ht
      omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  have c1 : Nat.Coprime p (p - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega)
      (by have := hp.pos; omega))
  have c4 : Nat.Coprime q (q - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 (Nat.not_dvd_of_pos_of_lt (by have := hq.two_le; omega)
      (by have := hq.pos; omega))
  have c2 : Nat.Coprime p (q - 1) := (Nat.Prime.coprime_iff_not_dvd hp).2 (key hp hq hpo hqo hsize)
  have c3 : Nat.Coprime q (p - 1) :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 (key hq hp hqo hpo hsize.symm)
  exact Nat.coprime_mul_iff_left.2
    ⟨Nat.coprime_mul_iff_right.2 ⟨c1, c2⟩, Nat.coprime_mul_iff_right.2 ⟨c3, c4⟩⟩

/-- **Correctness for the moduli of the DCR assumption.** If $N = pq$ for distinct odd primes $p$
and $q$ of the same bit length, then Paillier encryption with public key $N$ and secret key
$\varphi(N)$ is perfectly correct: decryption returns every message from every ciphertext that its
encryption outputs with positive probability.

Source: derived here, for [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
(Exercise 11.13(a), p. 462)][boneh2023graduate]. -/
theorem scheme_correct_of_prime_mul_prime {p q : ℕ} (hN : (N : ℕ) = p * q) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (hpo : Odd p) (hqo : Odd q) (hsize : p.size = q.size) :
    (scheme N).Correct :=
  scheme_correct N (hN ▸ coprime_totient_of_prime_mul_prime hp hq hpq hpo hqo hsize)

/-- **Paillier ciphertexts are shifted DCR residues.** For a positive integer $N$, any public
key and any message $m \in \mathbb{Z}_N$, the law of the Paillier encryption of $m$ is the law of
$(1 + N)^m z$ for $z$ drawn from the residue world of the DCR challenge, the $N$th power of a
uniform unit modulo $N^2$.

Source: derived here. -/
theorem enc_eq_map_dcrChallenge (pk : ℕ+) (m : ZMod N) :
    (scheme N).enc pk m = (dcrChallenge N true).map fun z => onePlusN N ^ m.val * z := by
  rw [CompositeResiduosity.dcrChallenge_true_eq_map_pow, PMF.map_comp]
  rfl

end Cslib.Crypto.PublicKey.Paillier
