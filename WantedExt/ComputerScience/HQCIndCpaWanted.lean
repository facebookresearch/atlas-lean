/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.HQC

@[expose] public noncomputable section

namespace Cslib.Crypto.HQC

open Cslib.Crypto.Framework

def wordBits {m : ℕ} (v : Word m) : Fin m → Bool :=
  fun i => decide (v i ≠ 0)

def ofBits {m : ℕ} (b : Fin m → Bool) : Word m :=
  fun i => if b i then 1 else 0

structure CircuitPubCPAAdversary (n l k : ℕ) where
  coins : ℕ
  choose : NANDCircuit (n + n + coins) (k + k)
  guess : NANDCircuit (n + n + (n + l) + coins) 1

namespace CircuitPubCPAAdversary

variable {n l k : ℕ}

def size (A : CircuitPubCPAAdversary n l k) : ℕ :=
  A.coins + A.choose.gates.length + A.guess.gates.length

def toPub (A : CircuitPubCPAAdversary n l k) :
    PubCPAAdversary (Word k) (Word n × Word n) (Word n × Word l) (Fin A.coins → Bool) where
  coins := uniform (Fin A.coins → Bool)
  choose pk r :=
    let out := A.choose.eval (Fin.append (Fin.append (wordBits pk.1) (wordBits pk.2)) r)
    (ofBits fun i => out (Fin.castAdd k i), ofBits fun i => out (Fin.natAdd k i))
  guess pk c r :=
    A.guess.eval (Fin.append (Fin.append (Fin.append (wordBits pk.1) (wordBits pk.2))
      (Fin.append (wordBits c.1) (wordBits c.2))) r) 0

end CircuitPubCPAAdversary

/-- **IND-CPA security of HQC under quasi-cyclic syndrome decoding.**

Let `H` be a family of HQC-PKE specifications indexed by the security parameter `t`
(`Cslib.Crypto.HQC.Family`): at each `t` a scheme over `F₂[X]/(X^(n t) - 1)` with public key
`(h, s)`, messages in `F₂^(k t)` and ciphertexts `(u, v)` with `v` truncated to the first
`n₁ t · n₂ t` coordinates. Assume that

* the truncation is proper: `n₁ t · n₂ t < n t` for every `t`;
* the parameters grow polynomially: `n t + k t ≤ c (t + 1) ^ e` for some `c, e` and all `t`;
* `H.securityAssumptions` holds: the two-block syndrome experiment `(h, x + h y)` and the
  three-block experiment `(h, s, r₁ + h r₂, s r₂ + e)` with `(h, s)` the public key, so
  `s = x + h y`, its last block kept whole, are each computationally indistinguishable from the
  uniform distribution with the same parities (`ComputationallyIndistinguishable`).

Let `A` be a family of adversaries given by NAND circuits: at each `t`, with `m t` uniform coin
bits, a circuit reads the bits of the public key and the coins and outputs two messages, and a
second circuit reads the public key, the challenge ciphertext and the same coins and outputs a
guess. Assume `m t` plus the numbers of gates of both circuits is bounded by a polynomial in `t`.
Then the public-key CPA advantage `|Pr[guess = b] - 1/2|` of `A t` against the scheme at `t`
(`pubCpaAdvantage`), where the challenge bit `b` selects which of the two messages is encrypted,
is negligible: it decays faster than every inverse power of `t + 1`.

The truncation is proper as in the specification, whose `n` is the first primitive prime greater
than `n₁ n₂` (its `n₁ n₂′`), with the last `ℓ = n − n₁ n₂` bits truncated (§2.3, p. 13). The
specification proves a concrete bound on the advantage of each adversary and does not state the
circuit adversary model, the asymptotic form or the polynomial growth of the parameters, which its
polynomial-time algorithms imply. Its three-block assumption takes `s` uniform of the key's parity
rather than the public key, truncates the last block to `n₁ n₂` coordinates and puts no parity
constraint on it; its two assumptions are weaker than the two here.

Source claims: "For any IND-CPA adversary $\mathcal{A}$ against the HQC-PKE scheme, there exists
adversaries $\mathcal{B}_1$ and $\mathcal{B}_2$ such that:
$\mathrm{Adv}^{\text{IND-CPA}}_{\text{HQC-PKE}}(\mathcal{A}) \le
\mathrm{Adv}_{\text{2-DQCSD-P}}(\mathcal{B}_1) + \mathrm{Adv}_{\text{3-DQCSD-PT}}(\mathcal{B}_2)$."
([P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, Version 5.1
(§6.2.1, Theorem 6.3, (10), p. 61)][gaborit2026hqc])

Sources: [P. Gaborit et al., *Hamming Quasi-Cyclic (HQC)*, Version 5.1
(§2.3, p. 13; §6.2.1, Theorem 6.3 and its proof, pp. 61–64)][gaborit2026hqc];
[C. Aguilar Melchor, O. Blazy, J.-C. Deneuville, P. Gaborit and G. Zémor,
*Efficient Encryption from Random Quasi-Cyclic Codes*
(§IV, Theorem 1)][aguilarmelchor2016efficient], for the scheme without truncation under the
decisional problems without parity. -/
theorem_wanted Family.negligible_pubCpaAdvantage {F : ℕ → Type*} [∀ t, Field (F t)]
    [∀ t, Fintype (F t)] {n n₁ n₂ k d : ℕ → ℕ} {R : (t : ℕ) → CyclicModel (n t)}
    {P : (t : ℕ) → Parameters (n t)} {C : (t : ℕ) → PublicCode (F t) (n₁ t) (n₂ t) (k t) (d t)}
    {hln : ∀ t, n₁ t * n₂ t ≤ n t} (H : Family R P C hln) (hlt : ∀ t, n₁ t * n₂ t < n t)
    (hpoly : PolynomialBound fun t => n t + k t) (hassume : H.securityAssumptions)
    (A : (t : ℕ) → CircuitPubCPAAdversary (n t) (n₁ t * n₂ t) (k t))
    (hA : PolynomialBound fun t => (A t).size) :
    Negligible fun t => pubCpaAdvantage (H.instances t).scheme (A t).toPub

end Cslib.Crypto.HQC
