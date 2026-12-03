/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.PrismaticFiniteCompletionMaps
public import MathlibExt.AlgebraicGeometry.CompletedFilteredPrismaticTensors
public import MathlibExt.AlgebraicGeometry.CompletedFilteredPrismaticTensorsFiniteTensorTransition
public import MathlibExt.AlgebraicGeometry.CompletedFilteredPrismaticTensorsCompletedFilteredInverse

/-!
# Completed filtered prismatic tensor construction requests

The coefficient rings, signed finite words, relative tensor, dual
evaluation, coefficient transitions and all finite completion maps are
fixed native operations. The derived limit resolves the actual finite
tower before taking products. The remaining request is `prismaticKInjectiveResolution`.
The finite tensor/evaluation recipe and its native projection comparisons use these results:

* `finiteTensorTransition` in
  `MathlibExt.AlgebraicGeometry.CompletedFilteredPrismaticTensorsFiniteTensorTransition`;
* `finiteCompletionMaps` in `MathlibExt.AlgebraicGeometry.PrismaticFiniteCompletionMaps`,
  which supplies the commuting squares from raw to resolved twists;
* `completedFilteredInverse` in
  `MathlibExt.AlgebraicGeometry.CompletedFilteredPrismaticTensorsCompletedFilteredInverse`.

No unfiltered tensor inversion or raw-product derived-limit equivalence
is requested. The source inverse is realized in the completion of the
actual filtered quotient tower.

Source: BMS19 arXiv:1802.03261v2, Theorem1.12(3), footnote3,
Sections5.1/7.3/7.4; Bhatt–Scholze arXiv:1905.08229v4,
Sections12–15.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.CompletedFilteredPrismaticTensors

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry AbsolutePrismaticBasis PrismaticFilteredTwists
open SyntomicNearbyComparisons CompletedFilteredPrismaticTensors
open MathlibExt (FunctorialKInjective)

attribute [local instance] HasDerivedCategory.standard

@[deprecated (since := "2026-12-03")]
alias finiteCompletionMaps :=
  MathlibExt.AlgebraicGeometry.CompletedFilteredPrismaticTensors.finiteCompletionMaps

public def_wanted prismaticKInjectiveResolution
    (p : ℕ) [Fact p.Prime] (A : QuasiSyntomicPrismSites.Ring p) :
    FunctorialKInjective (PrismaticNygaardCohomology.Sheaves p A)

end WantedExt.AlgebraicGeometry.CompletedFilteredPrismaticTensors
