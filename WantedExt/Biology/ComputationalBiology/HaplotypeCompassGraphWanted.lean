/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import WantedExt.Complexity.NPComplete.MinimumErrorCorrectionWanted
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

/-!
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

open Classical in
/-- **MWER as a decision problem.** A bitstring is accepted exactly when it decodes to an instance
`(m, rows, K)` that is well formed (every row has length `m` and entries at most `2`) and such
that `IsMWERFeasible (matrixOf i) K` holds.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (MWER). -/
noncomputable def mwerDec : MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := MinimumErrorCorrectionInstance) x with
  | some i => decide (MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection.WellFormed i ∧
      IsMWERFeasible (matrixOf i) i.2.2)
  | none => false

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

/-- **MWER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (membership in NP). -/
public theorem_wanted mwer_mem_NP : mwerDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MWER.** The reduction is polynomial-time and preserves the decision on every
bitstring.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Theorem 2 (reduction from
removing the fewest edges of a graph to make it bipartite). -/
public theorem_wanted satDec_polyManyOneRed_mwer :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec mwerDec

/-- **MWVR belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (membership in NP). -/
public theorem_wanted mwvr_mem_NP : mwvrDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to MWVR.** The reduction is polynomial-time and preserves the decision on every
bitstring.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1, Theorem 1. -/
public theorem_wanted satDec_polyManyOneRed_mwvr :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec mwvrDec

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
