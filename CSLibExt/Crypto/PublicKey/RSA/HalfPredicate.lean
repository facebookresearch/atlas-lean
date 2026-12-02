/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions
public import CSLibExt.Crypto.PublicKey.RSAInsecurity
public import Mathlib.Data.Nat.Size

/-!
# An oracle for the RSA half predicate inverts RSA

For natural numbers `N`, `x` and `r`, the half predicate `P_x(r) = [x r mod N > N / 2]` is the bit
`halfBit N x r`, true exactly when `2 (x r mod N) > N`.

* **The half bits determine `x`** (`halfDecode_halfBit`, `eq_of_halfBit_eq`): let `N` be odd, let
  `N ≤ 2 ^ m` and let `x < N`. Doubling modulo the odd `N` wraps around exactly when the value
  exceeds `N / 2`, so the bits `b_k = P_x(2 ^ k)` for `k < m` are the binary digits of
  `c = ⌊2 ^ m x / N⌋`, most significant first: `c = ∑_{k < m} b_k 2 ^ (m - 1 - k)`
  (`halfDigits_halfBit`). Then `c N ≤ 2 ^ m x < c N + N ≤ c N + 2 ^ m`, so `x = ⌈c N / 2 ^ m⌉`,
  which `halfDecode` computes as `⌊(c N + 2 ^ m - 1) / 2 ^ m⌋`; and two numbers below `N` with the
  same bits are equal.
* **Oddness is necessary** (`halfBit_half_eq_zero`): for an even `N > 0`, the distinct numbers
  `N / 2` and `0`, both below `N`, have the same half bit at every `r`.
* **Inverting RSA** (`halfInvert_encrypt`): let an RSA key (`Key`) have an odd modulus `n ≤ 2 ^ m`
  and public exponent `e`, and let `O : ZMod n → Bool` decide, for every RSA image `w ^ e`, whether
  `w > n / 2`, with `w` read as an integer in `[0, n)`. The inverter `halfInvert` queries `O` at
  `2 ^ (k e) y` for `k < m` and decodes the answers. For `y = x ^ e`, these queries are the images
  `(2 ^ k x) ^ e` of `2 ^ k x`, by the malleability of textbook RSA (`Key.encrypt_mul`, through
  `two_pow_mul_encrypt`), so the answers are the half bits of `x`, and the inverter outputs `x`, for
  every `x : ZMod n`, unit or not.
* **The RSA-inversion experiment** (`winProb_rsaGame_halfAdversary`): for a key distribution whose
  keys of positive probability all have odd moduli, and an oracle that decides the half predicate
  of preimages under each of those keys, the adversary `halfAdversary`, which runs the inverter with
  `m` the bit length of `n` and ignores its coins, wins `rsaGame` with probability `1`.
* **The least significant bit** (`lt_two_mul_val_iff`, `lsb_oracle_half`, `half_oracle_lsb`,
  `winProb_rsaGame_lsbAdversary`): for an odd `n`, `w > n / 2` exactly when the residue of `2 w` is
  odd. So, for an RSA key with odd modulus, an oracle for the least significant bit of preimages
  decides the half predicate of the preimage of `c` with one query, at `2 ^ e c`, and an oracle for
  the half predicate decides the least significant bit with one query, at `(2⁻¹) ^ e c`. The
  adversary `lsbAdversary`, which runs `halfAdversary` with the first of these, wins `rsaGame` with
  probability `1` given an oracle for the least significant bit.

`halfBit_oracle_inverts_rsa` collects these statements.

The oddness of the modulus is a hypothesis of every RSA statement here. A `Key` may have the prime
`2`, and then its modulus `n` is even: the preimages `0` and `n / 2` then have the same half bits
(`halfBit_half_eq_zero`), so the oracle answers the inverter's queries alike for both, as the tests
show for the key with primes `2` and `3`.

**Scope.** Running time is not treated here: `halfDecode`, `halfInvert`, `halfAdversary` and
`lsbAdversary` are explicit, and `halfInvert` queries its oracle `m` times. The oracles are perfect:
they answer correctly on every input. Alexi, Chor, Goldreich and Schnorr prove the stronger
statement in which the oracle is correct only with probability `1/2 + 1/poly` in the length of the
modulus, for the least significant bit (their Theorem 1) and for the characteristic function of an
interval of length `N / 2` (the Corollary to Theorem 1); that is not treated here.

## References

* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
  Exercise 12.21.
* W. Alexi, B. Chor, O. Goldreich and C. P. Schnorr, *RSA and Rabin Functions: Certain Parts Are
  as Hard as the Whole*, SIAM Journal on Computing 17(2) (1988), 194–209, Theorem 1 and the
  Corollary to Theorem 1 in Section 5.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.RSA

open Finset Cslib.Crypto.Framework Cslib.Crypto.PublicKey.Assumptions

/-! ### The half bits determine `x` -/

-- The half predicate `P_x(r) = [x r mod N > N / 2]`, as the bit `2 (x r mod N) > N`.
def halfBit (N x r : ℕ) : Bool := decide (N < 2 * (x * r % N))

-- The integer `∑_{k < m} b_k 2 ^ (m - 1 - k)`, whose binary digits, most significant first, are
-- `b 0, …, b (m - 1)`.
def halfDigits (m : ℕ) (b : ℕ → Bool) : ℕ := ∑ k ∈ range m, (b k).toNat * 2 ^ (m - 1 - k)

-- The decoding of the bits `b 0, …, b (m - 1)` for the modulus `N`: `⌈c N / 2 ^ m⌉` for
-- `c = halfDigits m b`, computed as `⌊(c N + 2 ^ m - 1) / 2 ^ m⌋`.
def halfDecode (N m : ℕ) (b : ℕ → Bool) : ℕ := (halfDigits m b * N + (2 ^ m - 1)) / 2 ^ m

theorem halfDigits_succ (m : ℕ) (b : ℕ → Bool) :
    halfDigits (m + 1) b = 2 * halfDigits m b + (b m).toNat := by
  unfold halfDigits
  rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_sum]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hk : k < m := mem_range.mp hk
  rw [show m - k = m - 1 - k + 1 by omega, pow_succ]
  ring

-- `halfDigits m b` reads only `b 0, …, b (m - 1)`.
theorem halfDigits_congr {m : ℕ} {b b' : ℕ → Bool} (h : ∀ k < m, b k = b' k) :
    halfDigits m b = halfDigits m b' :=
  sum_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]

-- Doubling modulo an odd `N` wraps around exactly when the value exceeds `N / 2`, so the half bits
-- `P_x(2 ^ k)`, `k < m`, are the binary digits of `⌊2 ^ m x / N⌋`, most significant first.
theorem halfDigits_halfBit {N x : ℕ} (hN : Odd N) (hx : x < N) (m : ℕ) :
    halfDigits m (fun k => halfBit N x (2 ^ k)) = x * 2 ^ m / N := by
  induction m with
  | zero => simp [halfDigits, Nat.div_eq_of_lt hx]
  | succ m ih =>
    rw [halfDigits_succ, ih]
    unfold halfBit
    have hN0 : 0 < N := hN.pos
    have hqr := Nat.div_add_mod (x * 2 ^ m) N
    have hr : x * 2 ^ m % N < N := Nat.mod_lt _ hN0
    set q := x * 2 ^ m / N
    set r := x * 2 ^ m % N
    have h2 : x * 2 ^ (m + 1) = 2 * (N * q + r) := by rw [hqr, pow_succ]; ring
    have hne : 2 * r ≠ N := fun h => by
      obtain ⟨t, ht⟩ := hN
      omega
    by_cases h : N < 2 * r
    · simp only [h, decide_true, Bool.toNat_true]
      symm
      apply Nat.div_eq_of_lt_le
      · rw [h2]; nlinarith
      · rw [h2]; nlinarith
    · simp only [h, decide_false, Bool.toNat_false, add_zero]
      have h' : 2 * r < N := by omega
      symm
      apply Nat.div_eq_of_lt_le
      · rw [h2]; nlinarith
      · rw [h2]; nlinarith

-- For an odd `N ≤ 2 ^ m` and `x < N`, decoding the half bits `P_x(2 ^ k)`, `k < m`, gives `x`.
theorem halfDecode_halfBit {N m x : ℕ} (hN : Odd N) (hm : N ≤ 2 ^ m) (hx : x < N) :
    halfDecode N m (fun k => halfBit N x (2 ^ k)) = x := by
  unfold halfDecode
  rw [halfDigits_halfBit hN hx]
  have hN0 : 0 < N := hN.pos
  have hqr := Nat.div_add_mod (x * 2 ^ m) N
  have hr : x * 2 ^ m % N < N := Nat.mod_lt _ hN0
  set c := x * 2 ^ m / N
  have hc : c * N = N * c := mul_comm c N
  have hpos : 0 < 2 ^ m := by positivity
  have h3 : (x + 1) * 2 ^ m = x * 2 ^ m + 2 ^ m := by ring
  apply Nat.div_eq_of_lt_le
  · omega
  · omega

-- For an odd `N ≤ 2 ^ m`, the half bits `P_x(2 ^ k)`, `k < m`, determine `x < N`.
theorem eq_of_halfBit_eq {N m x x' : ℕ} (hN : Odd N) (hm : N ≤ 2 ^ m) (hx : x < N)
    (hx' : x' < N) (h : ∀ k < m, halfBit N x (2 ^ k) = halfBit N x' (2 ^ k)) : x = x' := by
  rw [← halfDecode_halfBit hN hm hx, ← halfDecode_halfBit hN hm hx', halfDecode, halfDecode,
    halfDigits_congr h]

-- For an even `N`, `x = N / 2` has the same half bits as `x = 0`, at every `r`.
theorem halfBit_half_eq_zero {N : ℕ} (hN : Even N) (r : ℕ) :
    halfBit N (N / 2) r = halfBit N 0 r := by
  obtain ⟨t, rfl⟩ := hN
  unfold halfBit
  have h1 : (t + t) / 2 = t := by omega
  have h2 : t * r % (t + t) = t * (r % 2) := by
    rw [show t + t = t * 2 by ring, Nat.mul_mod_mul_left]
  have h3 : r % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rw [h1, h2, zero_mul, Nat.zero_mod, mul_zero, decide_eq_decide]
  constructor
  · intro h
    have : t * (r % 2) ≤ t := by
      calc t * (r % 2) ≤ t * 1 := Nat.mul_le_mul_left _ (by omega)
        _ = t := mul_one t
    omega
  · intro h
    omega

/-! ### Inverting RSA with an oracle for the half predicate -/

-- In `ZMod N`, the residue of `2 ^ k x` is `x * 2 ^ k mod N`.
theorem val_two_pow_mul {N : ℕ} [NeZero N] (k : ℕ) (x : ZMod N) :
    ((2 : ZMod N) ^ k * x).val = x.val * 2 ^ k % N := by
  have h : (2 : ZMod N) ^ k = ((2 ^ k : ℕ) : ZMod N) := by push_cast; rfl
  rw [h, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, mul_comm]

-- Malleability: `2 ^ (k e) x ^ e = (2 ^ k x) ^ e`, the RSA image of `2 ^ k x`.
theorem two_pow_mul_encrypt (key : Key) (k : ℕ) (x : ZMod key.n) :
    (2 : ZMod key.n) ^ (k * key.e) * key.encrypt x = key.encrypt (2 ^ k * x) := by
  rw [key.encrypt_mul, pow_mul]
  rfl

-- The inverter built from an oracle `O` for the public key `pk = (n, e)`: it queries `O` at
-- `2 ^ (k e) y` for `k < m` and decodes the answers, reduced modulo `n`.
def halfInvert (pk : PubKey) (m : ℕ) (O : ZMod pk.n → Bool) (y : ZMod pk.n) : ZMod pk.n :=
  (halfDecode pk.n m fun k => O (2 ^ (k * pk.e) * y) : ℕ)

-- With an oracle that decides, for every RSA image `w ^ e`, whether `w > n / 2`, the inverter
-- recovers every preimage, for an odd modulus `n ≤ 2 ^ m`.
theorem halfInvert_encrypt (key : Key) {m : ℕ} {O : ZMod key.n → Bool} (hN : Odd key.n)
    (hm : key.n ≤ 2 ^ m) (hO : ∀ w : ZMod key.n, O (key.encrypt w) = decide (key.n < 2 * w.val))
    (x : ZMod key.n) : halfInvert key.publicKey m O (key.encrypt x) = x := by
  have hbits : (fun k => O (2 ^ (k * key.e) * key.encrypt x)) =
      fun k => halfBit key.n x.val (2 ^ k) := by
    funext k
    rw [two_pow_mul_encrypt, hO, val_two_pow_mul]
    rfl
  change ((halfDecode key.n m fun k => O (2 ^ (k * key.e) * key.encrypt x) : ℕ) : ZMod key.n) = x
  rw [hbits, halfDecode_halfBit hN hm (ZMod.val_lt x), ZMod.natCast_zmod_val]

-- The RSA inverter built from an oracle `O` for every public key: on the public key `pk` and the
-- challenge `y`, it runs `halfInvert` with `m` the bit length of `pk.n`, and ignores its coins.
def halfAdversary {S : Type*} (O : (pk : PubKey) → ZMod pk.n → Bool) :
    (pk : PubKey) → ZMod pk.n → S → ZMod pk.n :=
  fun pk y _ => halfInvert pk pk.n.size (O pk) y

-- An inverter that answers every challenge correctly under every key in the support of `gen`
-- wins the RSA-inversion experiment with probability `1`.
theorem winProb_rsaGame_eq_one {S : Type*} [Fintype S] [Nonempty S] {gen : PMF Key}
    {A : (pk : PubKey) → ZMod pk.n → S → ZMod pk.n}
    (hA : ∀ key ∈ gen.support, ∀ (y : ZMod key.n) (s : S),
      (show ZMod key.n from A key.publicKey y s) ^ key.e = y) :
    winProb (rsaGame gen A) = 1 := by
  have h : rsaGame gen A = gen.bind fun _ => PMF.pure true := by
    unfold rsaGame
    ext b
    simp only [PMF.bind_apply]
    refine tsum_congr fun key => ?_
    by_cases hkey : key ∈ gen.support
    · have hconst : (fun ω : (ZMod key.n)ˣ × S =>
          decide ((show ZMod key.n from A key.publicKey (ω.1 : ZMod key.n) ω.2) ^ key.e =
            (ω.1 : ZMod key.n))) = Function.const _ true :=
        funext fun ω => by simp [hA key hkey]
      rw [hconst, PMF.map_const]
    · rw [PMF.mem_support_iff, not_not] at hkey
      simp [hkey]
  rw [h, PMF.bind_const, winProb_pure]
  rfl

-- With an oracle for the half predicate under every key in the support of `gen`, all of whose
-- moduli are odd, `halfAdversary` wins the RSA-inversion experiment with probability `1`.
theorem winProb_rsaGame_halfAdversary {S : Type*} [Fintype S] [Nonempty S] (gen : PMF Key)
    (O : (pk : PubKey) → ZMod pk.n → Bool)
    (hO : ∀ key ∈ gen.support, Odd key.n ∧
      ∀ w : ZMod key.n, O key.publicKey (key.encrypt w) = decide (key.n < 2 * w.val)) :
    winProb (rsaGame gen (halfAdversary (S := S) O)) = 1 := by
  refine winProb_rsaGame_eq_one fun key hkey y s => ?_
  obtain ⟨hN, hOk⟩ := hO key hkey
  obtain ⟨x, rfl⟩ := key.encrypt_bijective.surjective y
  change halfInvert key.publicKey key.n.size (O key.publicKey) (key.encrypt x) ^ key.e =
    key.encrypt x
  rw [halfInvert_encrypt key hN (Nat.lt_size_self _).le hOk]
  rfl

/-! ### The least significant bit -/

-- For an odd `n` and `w : ZMod n`, `w > n / 2` exactly when the residue of `2 w` is odd.
theorem lt_two_mul_val_iff {n : ℕ} [NeZero n] (hn : Odd n) (w : ZMod n) :
    n < 2 * w.val ↔ (2 * w).val % 2 = 1 := by
  have hw := ZMod.val_lt w
  obtain ⟨t, rfl⟩ := hn
  rw [ZMod.val_mul, ZMod.val_two_eq_two_mod, Nat.mod_mul_mod]
  by_cases h : 2 * w.val < 2 * t + 1
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have h1 : 2 * t + 1 ≤ 2 * w.val := by omega
    have h2 : 2 * w.val - (2 * t + 1) < 2 * t + 1 := by omega
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt h2]
    omega

-- From an oracle for the least significant bit of RSA preimages, one query at `2 ^ e c` decides
-- the half predicate of the preimage of `c`.
theorem lsb_oracle_half (key : Key) (hN : Odd key.n) {O : ZMod key.n → Bool}
    (hO : ∀ w : ZMod key.n, O (key.encrypt w) = decide (w.val % 2 = 1)) (w : ZMod key.n) :
    O (2 ^ key.e * key.encrypt w) = decide (key.n < 2 * w.val) := by
  have h : (2 : ZMod key.n) ^ key.e * key.encrypt w = key.encrypt (2 * w) := by
    rw [key.encrypt_mul]
    rfl
  rw [h, hO, decide_eq_decide]
  exact (lt_two_mul_val_iff hN w).symm

-- From an oracle for the half predicate of RSA preimages, one query at `(2⁻¹) ^ e c` decides the
-- least significant bit of the preimage of `c`.
theorem half_oracle_lsb (key : Key) (hN : Odd key.n) {O : ZMod key.n → Bool}
    (hO : ∀ w : ZMod key.n, O (key.encrypt w) = decide (key.n < 2 * w.val)) (w : ZMod key.n) :
    O (2⁻¹ ^ key.e * key.encrypt w) = decide (w.val % 2 = 1) := by
  have h2 : (2 : ZMod key.n) * 2⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.mpr hN)
    exact_mod_cast this
  have h : (2⁻¹ : ZMod key.n) ^ key.e * key.encrypt w = key.encrypt (2⁻¹ * w) := by
    rw [key.encrypt_mul]
    rfl
  rw [h, hO, decide_eq_decide, lt_two_mul_val_iff hN, ← mul_assoc, h2, one_mul]

-- The RSA inverter built from an oracle `O` for the least significant bit: `halfAdversary` run
-- with the oracle `c ↦ O pk (2 ^ e c)`.
def lsbAdversary {S : Type*} (O : (pk : PubKey) → ZMod pk.n → Bool) :
    (pk : PubKey) → ZMod pk.n → S → ZMod pk.n :=
  halfAdversary fun pk c => O pk (2 ^ pk.e * c)

-- With an oracle for the least significant bit under every key in the support of `gen`, all of
-- whose moduli are odd, `lsbAdversary` wins the RSA-inversion experiment with probability `1`.
theorem winProb_rsaGame_lsbAdversary {S : Type*} [Fintype S] [Nonempty S] (gen : PMF Key)
    (O : (pk : PubKey) → ZMod pk.n → Bool)
    (hO : ∀ key ∈ gen.support, Odd key.n ∧
      ∀ w : ZMod key.n, O key.publicKey (key.encrypt w) = decide (w.val % 2 = 1)) :
    winProb (rsaGame gen (lsbAdversary (S := S) O)) = 1 :=
  winProb_rsaGame_halfAdversary gen _ fun key hkey =>
    ⟨(hO key hkey).1, lsb_oracle_half key (hO key hkey).1 (hO key hkey).2⟩

/-! ### The statement -/

/-- **An oracle for the RSA half predicate inverts RSA.** For natural numbers $N$, $x$ and $r$,
let $P_x(r) = [\,xr \bmod N > N/2\,]$ be the bit that is $1$ exactly when $2\,(xr \bmod N) > N$.
For a natural number $m$ and bits $b_0, \dots, b_{m-1}$, let $c = \sum_{k<m} b_k 2^{m-1-k}$ and
$D_{N,m}(b_0, \dots, b_{m-1}) = \lfloor (cN + 2^m - 1)/2^m \rfloor$, which is
$\lceil cN/2^m \rceil$.

1. If $N$ is odd, $N \le 2^m$ and $x < N$, then $D_{N,m}(P_x(2^0), \dots, P_x(2^{m-1})) = x$,
   and every $x' < N$ with $P_{x'}(2^k) = P_x(2^k)$ for all $k < m$ equals $x$.
2. If $N > 0$ is even, then $0 < N/2 < N$ and $P_{N/2}(r) = P_0(r)$ for every $r$.
3. Let $(p, q, e, d)$ be an RSA key whose modulus $n = pq$ is odd, let $n \le 2^m$, and let $O$
   map $\mathbb{Z}/n\mathbb{Z}$ to bits so that $O(w^e) = [\,w > n/2\,]$ for every
   $w \in \mathbb{Z}/n\mathbb{Z}$, where $w$ is read as an integer in $[0, n)$. For
   $y \in \mathbb{Z}/n\mathbb{Z}$, let $I(y)$ be the residue modulo $n$ of
   $D_{n,m}(O(2^{0 \cdot e} y), \dots, O(2^{(m-1)e} y))$, computed from the answers of $O$ at
   $2^{ke} y$ for $k < m$. Then for every $x \in \mathbb{Z}/n\mathbb{Z}$, $2^{ke} x^e = (2^k x)^e$
   for every $k$, and $I(x^e) = x$.
4. Let $(p, q, e, d)$ be an RSA key whose modulus $n$ is odd, and let $O$ map
   $\mathbb{Z}/n\mathbb{Z}$ to bits. If $O(w^e)$ is the least significant bit of $w$ for every
   $w \in \mathbb{Z}/n\mathbb{Z}$, read as an integer in $[0, n)$, then $O(2^e w^e) = [\,w > n/2\,]$
   for every $w$. If $O(w^e) = [\,w > n/2\,]$ for every $w$, then $O((2^{-1})^e w^e)$ is the least
   significant bit of $w$ for every $w$, where $2^{-1}$ is the inverse of $2$ modulo $n$.
5. Let a distribution on RSA keys give positive probability only to keys with odd moduli, and let
   $O$ assign to every public key $(n, e)$ a map from $\mathbb{Z}/n\mathbb{Z}$ to bits. Consider the
   adversary that, on the public key $(n, e)$ and the challenge $y$, whatever its coins, outputs
   $I(y)$ as in 3, formed from the map that $O$ assigns to $(n, e)$ and with $m$ the bit length of
   $n$, so that $n < 2^m$. If $O(w^e) = [\,w > n/2\,]$ for every key of positive probability and
   every $w$, this adversary wins the RSA-inversion experiment with probability $1$. If $O(w^e)$ is
   the least significant bit of $w$ for every key of positive probability and every $w$, the same
   adversary run with $c \mapsto O(2^e c)$ in place of $O$ wins it with probability $1$.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023,
Exercise 12.21; W. Alexi, B. Chor, O. Goldreich and C. P. Schnorr, *RSA and Rabin Functions:
Certain Parts Are as Hard as the Whole*, SIAM Journal on Computing 17(2) (1988), 194–209,
Theorem 1 and the Corollary to Theorem 1 in Section 5. -/
theorem halfBit_oracle_inverts_rsa :
    (∀ {N m x : ℕ}, Odd N → N ≤ 2 ^ m → x < N →
      halfDecode N m (fun k => halfBit N x (2 ^ k)) = x ∧
        ∀ x' < N, (∀ k < m, halfBit N x' (2 ^ k) = halfBit N x (2 ^ k)) → x' = x) ∧
    (∀ {N : ℕ}, Even N → 0 < N →
      0 < N / 2 ∧ N / 2 < N ∧ ∀ r, halfBit N (N / 2) r = halfBit N 0 r) ∧
    (∀ (key : Key) {m : ℕ} (O : ZMod key.n → Bool), Odd key.n → key.n ≤ 2 ^ m →
      (∀ w : ZMod key.n, O (key.encrypt w) = decide (key.n < 2 * w.val)) →
      ∀ x : ZMod key.n,
        (∀ k, (2 : ZMod key.n) ^ (k * key.e) * key.encrypt x = key.encrypt (2 ^ k * x)) ∧
          halfInvert key.publicKey m O (key.encrypt x) = x) ∧
    (∀ (key : Key) (O : ZMod key.n → Bool), Odd key.n →
      ((∀ w : ZMod key.n, O (key.encrypt w) = decide (w.val % 2 = 1)) →
        ∀ w : ZMod key.n, O (2 ^ key.e * key.encrypt w) = decide (key.n < 2 * w.val)) ∧
      ((∀ w : ZMod key.n, O (key.encrypt w) = decide (key.n < 2 * w.val)) →
        ∀ w : ZMod key.n, O (2⁻¹ ^ key.e * key.encrypt w) = decide (w.val % 2 = 1))) ∧
    (∀ {S : Type} [Fintype S] [Nonempty S] (gen : PMF Key)
      (O : (pk : PubKey) → ZMod pk.n → Bool), (∀ key ∈ gen.support, Odd key.n) →
      ((∀ key ∈ gen.support, ∀ w : ZMod key.n,
          O key.publicKey (key.encrypt w) = decide (key.n < 2 * w.val)) →
        winProb (rsaGame gen (halfAdversary (S := S) O)) = 1) ∧
      ((∀ key ∈ gen.support, ∀ w : ZMod key.n,
          O key.publicKey (key.encrypt w) = decide (w.val % 2 = 1)) →
        winProb (rsaGame gen (lsbAdversary (S := S) O)) = 1)) := by
  refine ⟨fun hN hm hx => ⟨halfDecode_halfBit hN hm hx, fun x' hx' h =>
      eq_of_halfBit_eq hN hm hx' hx h⟩,
    fun hN hN0 => ⟨by obtain ⟨t, rfl⟩ := hN; omega, by omega, halfBit_half_eq_zero hN⟩,
    fun key m O hN hm hO x =>
      ⟨fun k => two_pow_mul_encrypt key k x, halfInvert_encrypt key hN hm hO x⟩,
    fun key O hN => ⟨lsb_oracle_half key hN, half_oracle_lsb key hN⟩,
    fun gen O hN => ⟨fun hO => ?_, fun hO => ?_⟩⟩
  · exact winProb_rsaGame_halfAdversary gen O fun key hkey => ⟨hN key hkey, hO key hkey⟩
  · exact winProb_rsaGame_lsbAdversary gen O fun key hkey => ⟨hN key hkey, hO key hkey⟩

end Cslib.Crypto.PublicKey.RSA
