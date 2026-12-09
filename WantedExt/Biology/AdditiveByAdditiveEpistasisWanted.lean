/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FisherDecomposition
public import Domains.Biology.StatisticalGenetics.ExpectedAdditiveFraction
public import Domains.Biology.AdditiveByAdditiveEpistasis

/-! # Additive-by-additive epistasis and allele frequency -/

@[expose] public section

namespace WantedExt.Biology.AdditiveByAdditiveEpistasisWanted

open Filter
open scoped BigOperators Topology
open MathlibExt.Biology.StatisticalGenetics.FisherDecomposition
open WantedExt.Biology.ExpectedAdditiveFractionWanted
  (uniformExpectation neutralExpectation neutralNormalizer)

end WantedExt.Biology.AdditiveByAdditiveEpistasisWanted
