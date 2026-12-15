/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionDefs
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraph
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Haplotype compass graphs: decoding instances and the MWVR decision problem

The definitions that the statements of
`WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted` use, moved here unchanged so
that their proofs can import them: `entryOfCode`, `matrixOf`, `MWVRInstance` and `mwvrDec`.

Kept word for word from `WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted`: the
module documentation below. It describes that module; any statement it records as deferred there
is not proved here.

# Minimum weighted edge and vertex removal on compass graphs are NP-complete

D. Aguiar and S. Istrail, *Haplotype assembly in polyploid genomes and identical by descent
shared tracts*, Bioinformatics 29 (2013), i352–i360,
<https://doi.org/10.1093/bioinformatics/btt213>,
PMCID PMC3694639, Section 3.1: Theorem 1 (MWVR is NP-hard), Theorem 2 (MWER is NP-hard) and
membership of both problems in NP.

An SNP–fragment matrix is encoded as in `MinimumErrorCorrectionWanted`: the number `m` of SNPs,
the rows (fragments) with entries `0`, `1` and `2` for `-`, and a bound `K`. The matrix
`matrixOf i` reads entry `0` as `some false`, `1` as `some true` and every other value as `none`.

* MWER: is there a set of compass-graph edges of total absolute weight at most `K` whose removal
  leaves no conflicting cycle (`IsMWERFeasible`)?
* MWVR: given a weight for each SNP, is there a set of SNPs of total weight at most `K` such that
  some phasing agrees with the majority-rule phasing of every remaining compass edge
  (`IsMWVRFeasible`)?

Encoding: an instance is decoded from a bitstring with the canonical
`MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings and malformed instances are
no-instances. Following `WantedExt/README.md`, each problem has two proof obligations: membership
in `Cslib.Complexity.NP` and a polynomial-time many-one reduction from SAT
(`Cslib.CookLevin.satDec`).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
  (MinimumErrorCorrectionInstance)
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

/-- **Allele of a matrix entry.** The code `0` is `some false` (allele `0`), `1` is `some true`
(allele `1`), and every other natural number is `none` (the entry `-`).

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2 (SNP–fragment matrix). -/
def entryOfCode : ℕ → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

/-- **SNP–fragment matrix of an instance.** For an instance `(m, rows, K)`, fragment `r` reads
`entryOfCode` of entry `k` of row `r` at SNP `k < m`, with a missing entry read as `2`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 2 (SNP–fragment matrix). -/
def matrixOf (i : MinimumErrorCorrectionInstance) : Fin i.2.1.length → Fin i.1 → Option Bool :=
  fun r k => entryOfCode ((i.2.1.get r).getD k 2)

/-- **MWVR instances.** A pair of an SNP–fragment matrix instance `(m, rows, K)` and a list of
SNP weights; SNP `k` has weight `ws.getD k 0`.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (the weight of each SNP in MWVR). -/
abbrev MWVRInstance := MinimumErrorCorrectionInstance × List ℕ

open Classical in
/-- **MWVR as a decision problem.** A bitstring is accepted exactly when it decodes to an instance
`((m, rows, K), ws)` whose matrix part is well formed, with `ws` of length `m`, and such that
`IsMWVRFeasible (matrixOf i.1) (fun k => i.2.getD k 0) K` holds.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (MWVR). -/
noncomputable def mwvrDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := MWVRInstance) x with
  | some i => decide (MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection.WellFormed i.1 ∧
      i.2.length = i.1.1 ∧ IsMWVRFeasible (matrixOf i.1) (fun k => i.2.getD k 0) i.1.2.2)
  | none => false

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
