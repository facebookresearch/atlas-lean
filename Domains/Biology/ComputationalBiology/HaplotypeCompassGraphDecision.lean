/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SNPFragmentEncoding
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

/-! # The encoded minimum weighted edge removal decision

The existing decision language is moved unchanged from `WantedExt`, so that a completed
machine reduction can state and prove its target without importing deferred statements.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
  (MinimumErrorCorrectionInstance)
open Domains.Biology.ComputationalBiology.HaplotypeCompassGraph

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

end WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted
