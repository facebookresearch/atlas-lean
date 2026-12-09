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
public import MathlibExt.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse

/-!
# Satisfiability in partial Boolean algebras of projectors: wanted statements

Two results of Dawar and Shah (LICS 2026) on the partial Boolean algebras of
`MathlibExt.QuantumInformation.PartialBooleanAlgebra` are proved:
`projectorClass_isPartialBooleanAlgebra` in
`MathlibExt.QuantumInformation.ProjectorSatisfiabilityProjectorClassIsPartialBooleanAlgebra`, and
`satWeak_eq_satStrong_of_closedUnderCollapse` in
`MathlibExt.QuantumInformation.ProjectorSatisfiabilitySatWeakEqSatStrongOfClosedUnderCollapse`.
-/

@[expose] public section

namespace WantedExt.QuantumInformation.ProjectorSatisfiabilityWanted

open MathlibExt.QuantumInformation.PartialBooleanAlgebra

universe u


end WantedExt.QuantumInformation.ProjectorSatisfiabilityWanted
