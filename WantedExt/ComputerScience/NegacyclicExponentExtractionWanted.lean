/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Protocols.LatticeFolding.StrongSamplingSet

@[expose] public section

open Polynomial

namespace Cslib.Crypto.Protocols.LatticeFolding

/-- The zero element and the coefficient-one monomials in the negacyclic quotient. -/
noncomputable def negacyclicMonomials (q j : ℕ) :
    Set (AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :=
  {b | b = 0 ∨ ∃ k : ℕ, k < 2 ^ j ∧
    b = AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ k}

/-- For `-2^j < a < 2^j`, the signed power `sgn(a) X^a`, with value zero at zero.
For negative `a`, the relation `X^(2^j) = -1` gives `-X^a = X^(a + 2^j)`. -/
noncomputable def negacyclicExp (q j : ℕ) (a : ℤ) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]) :=
  if a = 0 then 0 else
    AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^
      (if a < 0 then (a + (2 ^ j : ℕ)).toNat else a.toNat)

/-- The exponent encodings: for `d = 2^j`, `EXP(0) = {0, 1, X^(d/2)}` (natural-number division),
and `EXP(a) = {negacyclicExp q j a}` for `a ≠ 0`. -/
noncomputable def negacyclicExpSet (q j : ℕ) (a : ℤ) :
    Set (AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) :=
  if a = 0 then
    {0, 1, AdjoinRoot.root (X ^ (2 ^ j) + 1 : (ZMod q)[X]) ^ (2 ^ j / 2)}
  else {negacyclicExp q j a}

/-- The extraction element `∑_{1 ≤ i < 2^j/2} i (X^(-i) + X^i)`.
The polynomial representative uses `X^(-i) = -X^(2^j - i)`. -/
noncomputable def negacyclicExtractionElement (q j : ℕ) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]) :=
  AdjoinRoot.mk _ (∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ j / 2),
    C (i : ZMod q) * (X ^ i - X ^ (2 ^ j - i)))

/-- The constant coefficient of the canonical remainder in the negacyclic quotient. -/
noncomputable def negacyclicConstantTerm (q j : ℕ)
    (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])) : ZMod q :=
  (AdjoinRoot.modByMonicHom (show (X ^ (2 ^ j) + 1 : (ZMod q)[X]).Monic from by
    simpa using monic_X_pow_add_C (1 : ZMod q)
      (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0))) b).coeff 0

/-- Constant-term extraction of exponents in the negacyclic ring, from Boneh and Chen,
*LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*,
CRYPTO 2025, IACR ePrint 2025/247, Section 2, Lemma 2.2 and the definitions of `M`, `exp`,
and `EXP` (https://eprint.iacr.org/2025/247).

With `d = 2^j` and `d' = d/2`, every encoding of an integer in `(-d', d')` extracts that
integer modulo `q`. Conversely, monomiality together with the extraction equality recovers
an integer representative in this range and its encoding. Thus both checks certify a range
claim about the residue; monomiality alone does not bind a separately claimed residue.

The condition `0 < j` excludes `d = 1`, whose range is empty. The converse assumes
`d - 1 ≤ q`, which makes the in-range representative of each residue unique; without it a
residue need not determine which in-range integer was encoded, as `q = 3`, `d = 8`, and
`b = X^3` show. No primality or strong-sampling-set assumption is needed for extraction. -/
theorem_wanted constantTerm_exp_and_converse (q j : ℕ) (hj : 0 < j) :
    (∀ (a : ℤ) (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])),
      -(↑(2 ^ j / 2) : ℤ) < a → a < (↑(2 ^ j / 2) : ℤ) →
      b ∈ negacyclicExpSet q j a →
      negacyclicConstantTerm q j (b * negacyclicExtractionElement q j) = (a : ZMod q)) ∧
    (2 ^ j - 1 ≤ q →
      ∀ (a : ZMod q) (b : AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X])),
        b ∈ negacyclicMonomials q j →
        negacyclicConstantTerm q j (b * negacyclicExtractionElement q j) = a →
        ∃ t : ℤ, -(↑(2 ^ j / 2) : ℤ) < t ∧ t < (↑(2 ^ j / 2) : ℤ) ∧
          (t : ZMod q) = a ∧ b ∈ negacyclicExpSet q j t)

end Cslib.Crypto.Protocols.LatticeFolding
