/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.CommonSuperstringMultiplicities
public import WantedExt.Complexity.NPComplete.ShortestCommonSuperstringBinaryWanted

/-!
# NP-hardness of common superstring with multiplicities

Theorem 1 of Kapun and Tsarev for the Common Superstring with Multiplicities (CSM) problem of
`Domains.Biology.ComputationalBiology.CommonSuperstringMultiplicities`: CSM is NP-hard already
over the binary alphabet $\{0, 1\}$ (`csmDec_two_npHard`).

The decision problem is `csmDec 2`: given strings $S_1, \dots, S_n$ over $\{0, 1\}$ and
multiplicities $l_0, l_1$ written in unary, is there a string $S$ over $\{0, 1\}$ of which every
$S_i$ is a substring and with $L_0(S) = l_0$ and $L_1(S) = l_1$? Instances are decoded from
bitstrings with the repository's canonical `MetaMathlibExt.BitstringEncoding`; undecodable
bitstrings, and bitstrings decoding to malformed instances, are no-instances.

NP-hardness is `Cslib.Complexity.NPHard`: every decision problem in canonical NP has a
polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`) to the problem.
Membership in NP is not claimed. The source reduces from binary SHORTEST COMMON SUPERSTRING
(`MetaMathlibExt.Complexity.NPComplete.ShortestCommonSuperstringBinary`), whose NP-completeness
is itself recorded as wanted. The map of the source's reduction, with the length bound capped at
the total length of the strings, preserves the answer on every bitstring (`csmDec_fromSCSBits_eq`,
from
`Domains.Biology.ComputationalBiology.CommonSuperstringMultiplicities.csmDec_fromSCSBits_iff`);
its polynomial-time computability on bitstrings is not proved.

## References

* E. Kapun and F. Tsarev, *De Bruijn superwalk with multiplicities problem is NP-hard*,
  BMC Bioinformatics 14 (Suppl 5) (2013), S7, <https://doi.org/10.1186/1471-2105-14-S5-S7>,
  PMCID PMC3622630: section "NP-hardness proof", Theorem 1 and Lemmas 1–7.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CommonSuperstringMultiplicitiesWanted

open Domains.Biology.ComputationalBiology.CommonSuperstringMultiplicities
open MetaMathlibExt.Complexity.NPComplete

/-- **The map from binary SCS agrees with the SCS decision problem.** For every bitstring $x$,
the CSM decision problem over $\{0, 1\}$ accepts `fromSCSBits x` exactly when the binary
SHORTEST COMMON SUPERSTRING decision problem
(`ShortestCommonSuperstringBinary.shortestCommonSuperstringBinaryDec`) accepts $x$.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 1 and its proof (Lemmas 3 and 7). -/
theorem csmDec_fromSCSBits_eq (x : List Bool) :
    csmDec 2 (fromSCSBits x) =
      ShortestCommonSuperstringBinary.shortestCommonSuperstringBinaryDec x := by
  rw [Bool.eq_iff_iff, csmDec_fromSCSBits_iff]
  unfold ShortestCommonSuperstringBinary.shortestCommonSuperstringBinaryDec
  rcases MetaMathlibExt.BitstringEncoding.bitDecode
    (α := ShortestCommonSuperstring.ShortestCommonSuperstringInstance) x with _ | i
  · simp
  · simp only [Option.some.injEq]
    rw [exists_eq_left']
    simp only [ShortestCommonSuperstringBinary.WellFormed, ShortestCommonSuperstring.WellFormed,
      ShortestCommonSuperstring.ShortestCommonSuperstringFeasible]
    exact (fun (p : Prop) (inst : Decidable p) => (@decide_eq_true_iff p inst).symm) _ _

/-- **NP-hardness of common superstring with multiplicities** (Kapun and Tsarev, Theorem 1).
The Common Superstring with Multiplicities problem over the binary alphabet $\{0, 1\}$, which
takes strings $S_1, \dots, S_n$ over $\{0, 1\}$ and nonnegative integers $l_0, l_1$ written in
unary and asks whether some string $S$ over $\{0, 1\}$ has every $S_i$ as a substring and
exactly $l_c$ occurrences of each symbol $c$, is NP-hard (`Cslib.Complexity.NPHard`) as the
decision problem `csmDec 2` over the canonical bitstring encoding of instances: every decision
problem in NP has a polynomial-time many-one reduction to it.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 1; the proof is the reduction from binary
Shortest Common Superstring of Lemmas 1–7. -/
public theorem_wanted csmDec_two_npHard : Cslib.Complexity.NPHard (csmDec 2)

end WantedExt.Biology.ComputationalBiology.CommonSuperstringMultiplicitiesWanted
