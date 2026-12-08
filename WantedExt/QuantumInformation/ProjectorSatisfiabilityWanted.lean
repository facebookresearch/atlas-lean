/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.QuantumInformation.Foundations.PartialBooleanAlgebra
public import MathlibExt.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse

/-!
# Satisfiability in partial Boolean algebras of projectors: wanted statements

A result of Dawar and Shah (LICS 2026) on the partial Boolean algebras of
`MathlibExt.QuantumInformation.PartialBooleanAlgebra`: the projector algebras of nonzero real and
complex Hilbert spaces are partial Boolean algebras. The theorem
`satWeak_eq_satStrong_of_closedUnderCollapse` is proved in
`MathlibExt.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse`.
-/

@[expose] public section

namespace WantedExt.QuantumInformation.ProjectorSatisfiabilityWanted

open MathlibExt.QuantumInformation.PartialBooleanAlgebra

universe u

/-- **Projector algebras are partial Boolean algebras.** Let $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$. For every nonzero $\mathbb{K}$-Hilbert space $\mathcal{H}$, finite-dimensional
($\mathcal{H} = \mathbb{K}^d$, $d \ge 1$) or not, the orthogonal projections on $\mathcal{H}$
with $0$, $I$, commutation as commeasurability, $\neg E = I - E$, $E \vee F = E + F - EF$ and
$E \wedge F = EF$ form a partial Boolean algebra: every member of
$\mathbf{P}(\mathbb{K}^{<\omega})$ (`projectorClassFinDim`) and of $\mathbf{P}(\mathbb{K}^\infty)$
(`projectorClass`) is a partial Boolean algebra. The scalars range over `RCLike` fields, that is
$\mathbb{R}$ and $\mathbb{C}$.

Source: A. Dawar and N. Shah, Complexity of satisfiability in Kochen–Specker partial Boolean
algebras, 41st Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2026), LIPIcs 380,
37:1–37:25, 2026, doi:10.4230/LIPIcs.LICS.2026.37; arXiv:2602.24164v1, Definitions 2.1 and 5.1. -/
public theorem_wanted projectorClass_isPartialBooleanAlgebra (𝕜 : Type) [RCLike 𝕜] :
    (∀ X ∈ projectorClassFinDim 𝕜, X.2.IsPartialBooleanAlgebra) ∧
    (∀ X ∈ projectorClass.{u} 𝕜, X.2.IsPartialBooleanAlgebra)

end WantedExt.QuantumInformation.ProjectorSatisfiabilityWanted
