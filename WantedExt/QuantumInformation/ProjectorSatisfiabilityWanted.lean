/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.QuantumInformation.Foundations.PartialBooleanAlgebra
public import MathlibExt.QuantumInformation.ProjectorSatisfiabilityProjectorClassIsPartialBooleanAlgebra

/-!
# Satisfiability in partial Boolean algebras of projectors: wanted statements

A result of Dawar and Shah (LICS 2026) on the partial Boolean algebras of
`MathlibExt.QuantumInformation.PartialBooleanAlgebra`: weak and strong satisfiability coincide
on every class of partial Boolean algebras that is closed under collapse and omits the trivial
algebra. The theorem `projectorClass_isPartialBooleanAlgebra` is proved in
`MathlibExt.QuantumInformation.ProjectorSatisfiabilityProjectorClassIsPartialBooleanAlgebra`.
-/

@[expose] public section

namespace WantedExt.QuantumInformation.ProjectorSatisfiabilityWanted

open MathlibExt.QuantumInformation.PartialBooleanAlgebra

universe u

/-- **Weak and strong satisfiability coincide under collapse** (Proposition 3.3 of the source).
If $\mathcal{C}$ is a class of partial Boolean algebras that is closed under collapse and does not
contain the trivial algebra $\mathbf{1}$ (no member has $0 = 1$), then
$\mathbf{SAT}^{\ne 0}(\mathcal{C}) = \mathbf{SAT}^{=1}(\mathcal{C})$. A partial Boolean algebra
with $0 = 1$ has a single element, so "$\mathbf{1} \notin \mathcal{C}$" is stated as $0 \ne 1$ in
every member.

Source: A. Dawar and N. Shah, Complexity of satisfiability in Kochen–Specker partial Boolean
algebras, LICS 2026, LIPIcs 380, 37:1–37:25, doi:10.4230/LIPIcs.LICS.2026.37; arXiv:2602.24164v1,
Definitions 2.3, 2.4 and 3.2 and Proposition 3.3. -/
public theorem_wanted satWeak_eq_satStrong_of_closedUnderCollapse
    (C : Set (Σ A : Type u, PartialBooleanStructure A))
    (hC : ∀ X ∈ C, X.2.IsPartialBooleanAlgebra) (hcol : ClosedUnderCollapse C)
    (hnt : ∀ X ∈ C, X.2.zero ≠ X.2.one) :
    satWeak C = satStrong C

end WantedExt.QuantumInformation.ProjectorSatisfiabilityWanted
