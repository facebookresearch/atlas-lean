/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.Defs
public import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Verifier

/-!
# Existential second-order classes of graphs are in NP

The easy half of Fagin's theorem: if a class of graphs is definable in existential second-order
logic, the set of canonical encodings of its members is in NP. The certificate lists the
quantified relations as tables; the verifier decodes the graph, checks the table has length
`n * n`, and evaluates the fixed first-order formula.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

/-- **Existential second-order definable classes are in NP.** If a class $K$ of graphs is
existential second-order definable, then the set of canonical bitstring encodings of the
members of $K$ is in NP. -/
theorem faginEncodings_mem_NP_of_definable (K : Set FaginGraph) (hK : faginESODefinable K) :
    faginEncodings K ∈ MetaMathlibExt.ComplexityTheory.NP := by
  obtain ⟨k, φ, e, hK⟩ := hK
  exact ⟨NP.certPoly k (NP.maxArity φ), fun q => NP.spec k φ e (NP.maxArity φ) q.1 q.2,
    NP.isPolyTime_spec k φ e, fun x => NP.faginEncodings_iff_spec K k φ e hK x⟩

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
