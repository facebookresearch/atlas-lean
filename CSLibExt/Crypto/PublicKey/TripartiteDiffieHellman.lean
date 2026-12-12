/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.DiffieHellman
public import Cslib.Probability.PMF

/-!
# Tripartite Diffie–Hellman from a pairing

Joux's one-round protocol lets three parties agree on a key with one broadcast each. Let
`P : G₁` and `Q : G₂` be points of two groups and `e : G₁ →* G₂ →* Gt` a pairing, bilinear
because it is a homomorphism in each argument. All three groups are written multiplicatively
here, so the multiples `aP` and `aQ` of the usual additive notation are the powers `P ^ a` and
`Q ^ a`; for a secret `a` modulo `n` the power is `gpow P a = P ^ a.val` (`DiffieHellman.lean`).
Each of Alice, Bob and Carol picks a secret `a`, `b`, `c` modulo `n` and broadcasts
`broadcast P Q a = (P ^ a, Q ^ a)`. A party with secret `s` that receives `X` and `Y` from the
other two computes `partyKey e s X Y = e(X₁, Y₂) ^ s`: Alice computes `e(P_B, Q_C) ^ a`, Bob
`e(P_A, Q_C) ^ b` and Carol `e(P_A, Q_B) ^ c`.

* `keys_eq`: by bilinearity, all three keys equal `e(P, Q) ^ (a b c)`, for any exponents
  (including `0`) and any pairing.
* `keys_eq_of_card`: when `Gt` has order `n`, the three keys equal `e(P, Q) ^ (a b c)` with the
  product taken modulo `n`.
* That `e(P, Q)` generates `Gt` when `P` generates `G₁`, `Q` generates `G₂`, `Gt` has prime order
  `n` and `e` is non-degenerate (not identically `1`) is the general pairing lemma
  `Cslib.Crypto.Framework.zpowers_pairing_eq_top` in `Framework/AdmissiblePairing.lean`.
* `protocol` runs the protocol with independent uniform secrets modulo `n` and returns the
  public broadcasts (what a passive eavesdropper sees) and the three keys; `protocol_eq` and
  `keyA_eq_keyB_and_keyB_eq_keyC_of_mem_support` say that in every run the three keys agree and
  equal `e(P, Q) ^ (a b c)`.

No security statement (the bilinear Diffie–Hellman problem) is made here, and the protocol is
unauthenticated.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023,
  https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf, Section 23.6 (the protocol, for
  the Weil pairing, crediting A. Joux, "A one round protocol for tripartite Diffie–Hellman",
  ANTS IV, 2000), Theorem 23.29 (properties of the Weil pairing) and Corollary 23.31.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.TripartiteDiffieHellman

open Cslib.Probability.PMF (uniformOfFintype)

variable {G₁ G₂ Gt : Type*} [Group G₁] [Group G₂] [CommGroup Gt] {n : ℕ}

/-- **The broadcast of one party in tripartite Diffie–Hellman.** Let `G₁` and `G₂` be groups,
`P ∈ G₁`, `Q ∈ G₂` and `a` a secret modulo `n`. The party broadcasts the pair `(P ^ a, Q ^ a)`: in
additive notation `(aP, aQ)`. The exponent is the natural representative of `a`: in
`{0, …, n - 1}` when `n > 0`, and its absolute value when `n = 0`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023,
Section 23.6 (crediting A. Joux, ANTS IV, 2000), for the Weil pairing on two independent
`n`-torsion points of an elliptic curve,
https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf; here any two groups replace the
`n`-torsion of the curve. -/
def broadcast (P : G₁) (Q : G₂) (a : ZMod n) : G₁ × G₂ :=
  (gpow P a, gpow Q a)

/-- **The key computed by one party in tripartite Diffie–Hellman.** Let `G₁` and `G₂` be groups,
`Gt` a commutative group and `e : G₁ →* G₂ →* Gt` a bilinear pairing. A party with secret `s`
modulo `n` that receives the broadcasts `X, Y ∈ G₁ × G₂` of the other two parties computes
`e(X₁, Y₂) ^ s`, pairing the first point of `X` with the second point of `Y`, with `s` read as its
natural representative (in `{0, …, n - 1}` when `n > 0`, its absolute value when `n = 0`). Writing
`(P_A, Q_A)`, `(P_B, Q_B)` and `(P_C, Q_C)` for the broadcasts of Alice, Bob and Carol, Alice
computes `e(P_B, Q_C) ^ a`, Bob `e(P_A, Q_C) ^ b` and Carol `e(P_A, Q_B) ^ c`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023,
Section 23.6 (crediting A. Joux, ANTS IV, 2000), for the Weil pairing on two independent
`n`-torsion points of an elliptic curve,
https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf; here any bilinear pairing
replaces the Weil pairing. -/
def partyKey (e : G₁ →* G₂ →* Gt) (s : ZMod n) (X Y : G₁ × G₂) : Gt :=
  gpow (e X.1 Y.2) s

/-- Pairing powers of the two points raises the pairing value to the product of the exponents. -/
private theorem pairing_pow_pow (e : G₁ →* G₂ →* Gt) (P : G₁) (Q : G₂) (k m : ℕ) :
    e (P ^ k) (Q ^ m) = e P Q ^ (k * m) := by
  rw [map_pow (e (P ^ k)) Q m, map_pow e P k, MonoidHom.pow_apply, ← pow_mul]

/-- The key computed from two broadcasts with secrets `x` and `y` by a party with secret `s` is
`e(P, Q) ^ (x y s)`. -/
private theorem partyKey_broadcast (e : G₁ →* G₂ →* Gt) (P : G₁) (Q : G₂) (s x y : ZMod n) :
    partyKey e s (broadcast P Q x) (broadcast P Q y) = e P Q ^ (x.val * y.val * s.val) := by
  simp only [partyKey, broadcast, gpow, pairing_pow_pow, ← pow_mul]

/-- **The three parties of tripartite Diffie–Hellman agree on `e(P, Q) ^ (abc)`.** Let `G₁` and
`G₂` be groups, `Gt` a commutative group, `e : G₁ →* G₂ →* Gt` a bilinear pairing, `P ∈ G₁`,
`Q ∈ G₂` and `a, b, c` secrets modulo `n`. Alice, receiving the broadcasts `(P ^ b, Q ^ b)` of
Bob and `(P ^ c, Q ^ c)` of Carol, computes `e(P ^ b, Q ^ c) ^ a`; Bob computes
`e(P ^ a, Q ^ c) ^ b` and Carol `e(P ^ a, Q ^ b) ^ c`. All three equal `e(P, Q) ^ (a b c)`, with
the exponents read as their natural representatives (in `{0, …, n - 1}` when `n > 0`, absolute
values when `n = 0`); this includes the case where some exponent is `0`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023,
Section 23.6 (crediting A. Joux, ANTS IV, 2000), for the Weil pairing on two independent
`n`-torsion points of an elliptic curve,
https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf; derived here: any
bilinear pairing in place of the Weil pairing. -/
theorem keys_eq (e : G₁ →* G₂ →* Gt) (P : G₁) (Q : G₂) (a b c : ZMod n) :
    partyKey e a (broadcast P Q b) (broadcast P Q c) = e P Q ^ (a.val * b.val * c.val) ∧
      partyKey e b (broadcast P Q a) (broadcast P Q c) = e P Q ^ (a.val * b.val * c.val) ∧
      partyKey e c (broadcast P Q a) (broadcast P Q b) = e P Q ^ (a.val * b.val * c.val) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [partyKey_broadcast] <;> congr 1 <;> ring

/-- **The common tripartite key with exponents modulo `n`.** Let `G₁` and `G₂` be groups, `Gt` a
commutative group of order `n`, `e : G₁ →* G₂ →* Gt` a bilinear pairing, `P ∈ G₁`,
`Q ∈ G₂` and `a, b, c` secrets modulo `n`. The keys `e(P ^ b, Q ^ c) ^ a` of Alice,
`e(P ^ a, Q ^ c) ^ b` of Bob and `e(P ^ a, Q ^ b) ^ c` of Carol all equal `e(P, Q) ^ (a b c)`,
where `a b c` is the product in `ℤ/nℤ` read as its representative in `{0, …, n - 1}` (for an
infinite `Gt`, `Nat.card Gt = 0`, so `n = 0` and exponents are integers read through their
absolute values).

Source: A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023,
Section 23.6 (crediting A. Joux, ANTS IV, 2000), for the Weil pairing on two independent
`n`-torsion points of an elliptic curve,
https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf; derived here: the
reduction of the exponent modulo `n` and any bilinear pairing. -/
theorem keys_eq_of_card (hcard : Nat.card Gt = n) (e : G₁ →* G₂ →* Gt) (P : G₁) (Q : G₂)
    (a b c : ZMod n) :
    partyKey e a (broadcast P Q b) (broadcast P Q c) = gpow (e P Q) (a * b * c) ∧
      partyKey e b (broadcast P Q a) (broadcast P Q c) = gpow (e P Q) (a * b * c) ∧
      partyKey e c (broadcast P Q a) (broadcast P Q b) = gpow (e P Q) (a * b * c) := by
  have hx : e P Q ^ n = 1 := hcard ▸ pow_card_eq_one'
  have key : e P Q ^ (a.val * b.val * c.val) = gpow (e P Q) (a * b * c) := by
    rw [gpow_mul hx, gpow_mul hx]
    simp only [gpow, ← pow_mul]
  obtain ⟨h₁, h₂, h₃⟩ := keys_eq e P Q a b c
  exact ⟨h₁.trans key, h₂.trans key, h₃.trans key⟩

/-- **The outcome of one run of tripartite Diffie–Hellman**: the three public broadcasts, which
are what a passive eavesdropper sees, and the keys computed by Alice, Bob and Carol.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023,
Section 23.6 (crediting A. Joux, ANTS IV, 2000), which lists the points each party sends and the
key each computes, https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf; the source does
not define this record of a run. -/
structure Transcript (G₁ G₂ Gt : Type*) where
  /-- Alice's broadcast `(P ^ a, Q ^ a)`. -/
  pubA : G₁ × G₂
  /-- Bob's broadcast `(P ^ b, Q ^ b)`. -/
  pubB : G₁ × G₂
  /-- Carol's broadcast `(P ^ c, Q ^ c)`. -/
  pubC : G₁ × G₂
  /-- Alice's key `e(P_B, Q_C) ^ a`. -/
  keyA : Gt
  /-- Bob's key `e(P_A, Q_C) ^ b`. -/
  keyB : Gt
  /-- Carol's key `e(P_A, Q_B) ^ c`. -/
  keyC : Gt

/-- **Joux's one-round tripartite Diffie–Hellman protocol.** Let `G₁` and `G₂` be groups, `Gt` a
commutative group, `e : G₁ →* G₂ →* Gt` a bilinear pairing, `P ∈ G₁`, `Q ∈ G₂` and `n ≠ 0`. Alice,
Bob and Carol choose secrets `a`, `b`, `c` independently and uniformly modulo `n` and in a single
round broadcast `(P_A, Q_A) = (P ^ a, Q ^ a)`, `(P_B, Q_B) = (P ^ b, Q ^ b)` and
`(P_C, Q_C) = (P ^ c, Q ^ c)`. Alice computes `e(P_B, Q_C) ^ a`, Bob `e(P_A, Q_C) ^ b` and Carol
`e(P_A, Q_B) ^ c`; every exponent here is read as its natural representative in `{0, …, n - 1}`.
The run returns the three broadcasts and the three keys.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023,
Section 23.6 (crediting A. Joux, ANTS IV, 2000), for the Weil pairing on two independent
`n`-torsion points of an elliptic curve,
https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf; the source picks random integers
and describes the run in words, while here the secrets are independent and uniform modulo `n`,
the pairing is any bilinear pairing and the run is a distribution. -/
noncomputable def protocol (n : ℕ) [NeZero n] (P : G₁) (Q : G₂) (e : G₁ →* G₂ →* Gt) :
    PMF (Transcript G₁ G₂ Gt) :=
  (uniformOfFintype (ZMod n)).bind fun a =>
    (uniformOfFintype (ZMod n)).bind fun b =>
      (uniformOfFintype (ZMod n)).map fun c =>
        { pubA := broadcast P Q a, pubB := broadcast P Q b, pubC := broadcast P Q c,
          keyA := partyKey e a (broadcast P Q b) (broadcast P Q c),
          keyB := partyKey e b (broadcast P Q a) (broadcast P Q c),
          keyC := partyKey e c (broadcast P Q a) (broadcast P Q b) }

/-- **In every run of tripartite Diffie–Hellman the three keys equal `e(P, Q) ^ (abc)`.** Let
`G₁` and `G₂` be groups, `Gt` a commutative group, `e : G₁ →* G₂ →* Gt` a bilinear pairing,
`P ∈ G₁`, `Q ∈ G₂` and `n ≠ 0`. In a run, Alice, Bob and Carol draw secrets `a`, `b`, `c`
independently and uniformly modulo `n`, broadcast `(P ^ a, Q ^ a)`, `(P ^ b, Q ^ b)` and
`(P ^ c, Q ^ c)`, and compute the keys `e(P ^ b, Q ^ c) ^ a`, `e(P ^ a, Q ^ c) ^ b` and
`e(P ^ a, Q ^ b) ^ c`. As a distribution of the three broadcasts and the three keys, a run is the
same as drawing `a`, `b`, `c` in the same way and giving each party the key `e(P, Q) ^ (a b c)`
beside the same broadcasts (exponents read as their natural representatives, in
`{0, …, n - 1}`).

Source: A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023,
Section 23.6 (crediting A. Joux, ANTS IV, 2000), which computes each party's key as
`e_n(P, Q) ^ (abc)` for random integers `a`, `b`, `c` and the Weil pairing on two independent
`n`-torsion points of an elliptic curve,
https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf; derived here: any bilinear
pairing, and the identity of distributions for independent uniform secrets modulo `n`. -/
theorem protocol_eq (n : ℕ) [NeZero n] (P : G₁) (Q : G₂) (e : G₁ →* G₂ →* Gt) :
    protocol n P Q e =
      (uniformOfFintype (ZMod n)).bind fun a =>
        (uniformOfFintype (ZMod n)).bind fun b =>
          (uniformOfFintype (ZMod n)).map fun c =>
            { pubA := broadcast P Q a, pubB := broadcast P Q b, pubC := broadcast P Q c,
              keyA := e P Q ^ (a.val * b.val * c.val),
              keyB := e P Q ^ (a.val * b.val * c.val),
              keyC := e P Q ^ (a.val * b.val * c.val) } := by
  simp only [protocol, partyKey_broadcast, mul_comm, mul_left_comm, mul_assoc]

/-- **Agreement in every run.** Let `G₁` and `G₂` be groups, `Gt` a commutative group,
`e : G₁ →* G₂ →* Gt` a bilinear pairing, `P ∈ G₁`, `Q ∈ G₂` and `n ≠ 0`. In a run of tripartite
Diffie–Hellman, Alice, Bob and Carol draw secrets `a`, `b`, `c` independently and uniformly
modulo `n`, broadcast `(P ^ a, Q ^ a)`, `(P ^ b, Q ^ b)` and `(P ^ c, Q ^ c)`, and compute the
keys `e(P ^ b, Q ^ c) ^ a`, `e(P ^ a, Q ^ c) ^ b` and `e(P ^ a, Q ^ b) ^ c` (every exponent read
as its natural representative in `{0, …, n - 1}`). Every possible outcome of a run gives Alice,
Bob and Carol the same key.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, Lecture 23 notes, MIT, Fall 2023,
Section 23.6 (crediting A. Joux, ANTS IV, 2000), which shows that the three keys agree for any
integers `a`, `b`, `c`, for the Weil pairing on two independent `n`-torsion points of an
elliptic curve, https://math.mit.edu/classes/18.783/2023/LectureNotes23.pdf; derived here: any
bilinear pairing. -/
theorem keyA_eq_keyB_and_keyB_eq_keyC_of_mem_support (n : ℕ) [NeZero n] (P : G₁) (Q : G₂)
    (e : G₁ →* G₂ →* Gt) {t : Transcript G₁ G₂ Gt} (ht : t ∈ (protocol n P Q e).support) :
    t.keyA = t.keyB ∧ t.keyB = t.keyC := by
  rw [protocol_eq] at ht
  simp only [PMF.support_bind, PMF.support_map, Set.mem_iUnion, Set.mem_image] at ht
  obtain ⟨a, -, b, -, c, -, rfl⟩ := ht
  exact ⟨rfl, rfl⟩

end Cslib.Crypto.PublicKey.TripartiteDiffieHellman
