/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.PublicKey.MLKEM.NegacyclicCoefficients

namespace Cslib.Crypto.PublicKey.MLKEM

/-- **Coefficient compression in ML-KEM.** For an odd modulus `q` and natural width `d` with
`2 ^ d < q`, compression rounds `2 ^ d * x.val / q` to the nearest integer and reduces modulo
`2 ^ d`; decompression rounds `q * y.val / 2 ^ d`. Both use canonical nonnegative
representatives and break ties upward. The maps act coefficientwise on the canonical
representative in `R_q = ℤ_q[X]/(X^n + 1)`, with `n > 0` for the coefficient-vector model.
One-bit decompression sends `0` to `0` and `1` to `(q + 1) / 2` (natural division).
ML-KEM uses `q = 3329` and `n = 256`.

Sources: National Institute of Standards and Technology, *Module-Lattice-Based
Key-Encapsulation Mechanism Standard*, FIPS 203 (2024), §2.3, §2.4.4, §2.4.8 and §4.2.1,
Eqs. (4.7)–(4.8); Roberto Avanzi et al., *CRYSTALS-Kyber: Algorithm Specifications and
Supporting Documentation*, version 3.02 (4 August 2021), §1.1, pp. 4–5. -/
public theorem_wanted coefficientCompression_spec (q d : ℕ) [NeZero q]
    (hq : Odd q) (hd : 2 ^ d < q) :
    (∀ x : ZMod q, (coefficientCompression q d).1 x =
      (round ((2 : ℚ) ^ d * x.val / q) : ZMod (2 ^ d))) ∧
    (∀ y : ZMod (2 ^ d), (coefficientCompression q d).2 y =
      (round ((q : ℚ) * y.val / (2 : ℚ) ^ d) : ZMod q)) ∧
    (∀ (n : ℕ) [NeZero n] (f : NegacyclicRing (ZMod q) n),
      compressPolynomial d (NeZero.pos n) f =
        (coefficientCompression q d).1 ∘ NegacyclicRing.coeffEquiv (ZMod q) n f) ∧
    (∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod (2 ^ d)),
      NegacyclicRing.coeffEquiv (ZMod q) n (decompressPolynomial d a) =
        (coefficientCompression q d).2 ∘ a) ∧
    (coefficientCompression q 1).2 0 = 0 ∧
    (coefficientCompression q 1).2 1 = ((q + 1) / 2 : ℕ)

end Cslib.Crypto.PublicKey.MLKEM
