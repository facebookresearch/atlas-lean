/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphDecision
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP.Main

/-!
# Minimum weighted vertex removal on compass graphs is in NP

D. Aguiar and S. Istrail, *Haplotype assembly in polyploid genomes and identical by descent
shared tracts*, Bioinformatics 29 (2013), i352–i360,
<https://doi.org/10.1093/bioinformatics/btt213>,
PMCID PMC3694639, Section 3.1: membership of MWVR in NP.

The certificate is the set of removed SNPs and a phasing, written as one alternating bit string,
the slack between their weight and the bound, and padding. The verifier reads the instance and
the certificate, checks the lengths and the weight bound, reads the rows into entry classes one
entry per step, starts a table with one cell for each pair of columns from the removed-SNP bits
and the phasing, updates every cell with every row, and checks that every cell is acceptable. The
two machines move a constant number of list elements per step, so `IsPolyTime.iterate` runs them
in polynomial time; the padding pays for the steps of the second machine.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open Domains.Biology.ComputationalBiology.HaplotypeCompassGraphMemNP
open Cslib.Complexity.PolynomialEncoding.Fueled

/-- **MWVR belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time.

Source: D. Aguiar and S. Istrail, Haplotype assembly in polyploid genomes and identical by descent
shared tracts, Bioinformatics 29 (2013), i352–i360, Section 3.1 (membership in NP). -/
public theorem mwvr_mem_NP : mwvrDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_fueled initV isPolyTime_initV tick1 rep_tick1.isPolyTime 120 tick1_growth
    accOf isPolyTime_accOf
    ((Polynomial.X + 1) * ((Polynomial.X + 1) * (Polynomial.X + 3) + 1) +
      Polynomial.C 6 * Polynomial.X + Polynomial.C 6) ?_ ?_
  · intro x w h
    exact mwvrDec_of_accept x w h
  · intro x hx
    obtain ⟨w, hw, hacc⟩ := accept_of_mwvrDec x hx
    refine ⟨w, ?_, hacc⟩
    simpa [certBound] using hw

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
