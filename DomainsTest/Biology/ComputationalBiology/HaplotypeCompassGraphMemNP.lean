/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
public meta import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

/-!
# Tests of the minimum weighted vertex removal verifier

Executed fixtures: the pair table of a two-column matrix with one fragment that reads different
alleles at the two columns, and the whole verifier on an instance with two SNPs of weights `3`
and `4`: with the bound `0` it accepts the phasing that separates the SNPs and rejects the one
that joins them, and with the bound `3` it accepts the certificate that removes the first SNP.
The padding of each certificate pays for the steps of the table machine. Each run throws on a
disagreement.
-/

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP

open MetaMathlibExt BitstringEncoding
open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted (MWVRInstance)

/-- One fragment with the entries `0` and `1` at the two SNPs. -/
private def rowsDiff : List (List E) := [[cls 0, cls 1]]

-- The table has one cell for each pair of columns `k ≤ l`: the diagonal cells are skipped.
#guard (finalTab [(false, false), (false, true)] rowsDiff).length = 3

-- Opposite phases satisfy the fragment; equal phases do not.
#guard (finalTab [(false, false), (false, true)] rowsDiff).all okCell
#guard !(finalTab [(false, false), (false, false)] rowsDiff).all okCell

/-- The instance with two SNPs, one fragment that reads `0` and `1`, the bound `K` and the
weights `3` and `4`. -/
private def instance2 (K : ℕ) : List Bool :=
  bitEncode (((2, [[0, 1]], K), [3, 4]) : MWVRInstance)

/-- A certificate: the removed SNPs, the phasing, the slack and the padding. -/
private def cert (L h : List Bool) (slack : ℕ) : List Bool :=
  wEnc (interleave L h) (Computability.encodeNat slack) (List.replicate 400 false)

/-- Whether the verifier accepts the certificate. -/
private def accepts (x w : List Bool) : Bool :=
  accOf (tick1^[(bitEncode (initV (x, w))).length + 1] (initV (x, w)))

-- Bound `0`: nothing is removed, and the phases must differ.
#guard accepts (instance2 0) (cert [false, false] [false, true] 0)
#guard !accepts (instance2 0) (cert [false, false] [false, false] 0)

-- Bound `3`: the first SNP is removed, so any phasing is accepted.
#guard accepts (instance2 3) (cert [true, false] [false, false] 0)

-- Removing the first SNP costs `3`, which exceeds the bound `0`.
#guard !accepts (instance2 0) (cert [true, false] [false, false] 0)

-- A slack that does not make up the bound is rejected.
#guard !accepts (instance2 3) (cert [true, false] [false, false] 1)

-- An instance whose rows do not have the length of the phasing is rejected.
#guard !accepts (instance2 0) (cert [false] [true] 0)

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
