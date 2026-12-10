/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.IPEqualsPSPACE
public import CSLibExt.Complexity.KeyTheorems.TQBFPSPACEComplete
public import CSLibExt.Complexity.KeyTheorems.NPSubsetPSPACE

/-! Tests for `ip_eq_pspace` and `tqbf_pspace_complete`: both inclusions of IP = PSPACE, TQBF has
an interactive proof and is PSPACE-hard, and NP is contained in IP. -/

namespace CSLibExtTest.Complexity.KeyTheorems.IPEqualsPSPACE

open MetaMathlibExt.Complexity.KeyTheorems Cslib.Complexity.Classes

/-- The inclusion `PSPACE ⊆ IP`, the direction proved by arithmetization. -/
example : PSPACE ⊆ IP := IPEqualsPSPACE.ip_eq_pspace ▸ subset_rfl

/-- The inclusion `IP ⊆ PSPACE`. -/
example : IP ⊆ PSPACE := IPEqualsPSPACE.ip_eq_pspace ▸ subset_rfl

/-- TQBF has an interactive proof. -/
example : TQBFPSPACEComplete.tqbfDec ∈ IP :=
  IPEqualsPSPACE.ip_eq_pspace ▸ TQBFPSPACEComplete.tqbf_pspace_complete.1

/-- Every problem with an interactive proof reduces to TQBF in polynomial time. -/
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem) (h : L ∈ IP) :
    Cslib.CookLevin.PolyManyOneRed L TQBFPSPACEComplete.tqbfDec :=
  TQBFPSPACEComplete.tqbf_pspace_complete.2 L (IPEqualsPSPACE.ip_eq_pspace ▸ h)

/-- Corollary: `NP ⊆ IP`. -/
example : MetaMathlibExt.ComplexityTheory.NP ⊆ IP :=
  IPEqualsPSPACE.ip_eq_pspace ▸ NPSubsetPSPACE.np_subset_pspace

end CSLibExtTest.Complexity.KeyTheorems.IPEqualsPSPACE
