/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Crypto.Protocols.Commitment.Scheme
public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CSLibExt.Crypto.Protocols.Commitment.Binding
public import CSLibExt.Crypto.SymmetricKey.PRG

/-!
# Naor's bit commitment from a pseudorandom generator

Naor's bit-commitment protocol (Naor, Section 3, p. 154): the receiver sends a uniform mask
`R ∈ {0,1}^{3n}`; to commit to a bit `b` the sender picks a uniform seed `s ∈ {0,1}^n` and
sends `c = G(s)` for `b = 0` and `c = G(s) ⊕ R` for `b = 1`; to open it reveals `(b, s)` and
the receiver checks the corresponding equation.

`naorBitCommitment` packages this as wanted data: the honest receiver's mask distribution
together with the family of commitment schemes indexed by the mask. The generator `G` is a
plain function, as in `Cslib.Crypto.PRG.PRGSecure` (so `G n` of a secure family instantiates
it); the two components plug directly into
`Cslib.Crypto.Protocols.Commitment.bindingGame`. A bundled-generator variant for fixed `n`
is already formalized as `Cslib.Crypto.Protocols.Commitment.Naor.protocol`.

## References

* M. Naor, *Bit Commitment Using Pseudorandomness*, Journal of Cryptology 4(2), pp. 151–158
  (1991), Section 3, "Bit-Commitment Protocol," p. 154.
-/

@[expose] public section

namespace Cslib.Crypto.NaorBitCommitment

open Cslib.Crypto.Protocols.Commitment (Scheme)
open Cslib.Probability.PMF (uniformOfFintype)

/-- **Naor's bit-commitment protocol** (Naor, Section 3, p. 154). Given a generator `G` from `n`
bits to `3 * n` bits, the first component samples the receiver's public mask `R` uniformly from
all `3 * n`-bit strings. For a fixed `R`, the second component is a commitment scheme that
commits to a bit `b` by sampling a fresh uniform `n`-bit seed `s` and publishing `G s` for
`b = false` or `G s` XOR `R` for `b = true`, with opening seed `s`; verification of a claimed
bit `b` and seed `s` against a commitment `c` accepts exactly when recomputing the corresponding
value gives `c`. Bit strings are finite and nonempty, so both uniform distributions exist. For
`n = 0` the mask, seed and commitment are all the unique empty string.

Source: M. Naor, "Bit Commitment Using Pseudorandomness", Journal of Cryptology 4(2), 1991. -/
public def_wanted naorBitCommitment {n : ℕ} (G : BitString n → BitString (3 * n)) :
    { proto : PMF (BitString (3 * n)) ×
        (BitString (3 * n) → Scheme Bool (BitString (3 * n)) (BitString n)) //
      proto.1 = uniformOfFintype (BitString (3 * n)) ∧
      (∀ R b, (proto.2 R).commit b =
        (uniformOfFintype (BitString n)).map fun s =>
          ((if b then fun i => Bool.xor (G s i) (R i) else G s), s)) ∧
      (∀ R b c s, (proto.2 R).Accepts b c s ↔
        c = (if b then fun i => Bool.xor (G s i) (R i) else G s)) }

end Cslib.Crypto.NaorBitCommitment
