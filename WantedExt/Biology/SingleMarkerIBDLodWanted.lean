/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.WithBot
public import Domains.Biology.StatisticalGenetics.SingleMarkerIBDLod

/-! # Single-marker IBD1 LOD scores with independent allele errors -/

@[expose] public section

namespace WantedExt.Biology.SingleMarkerIBDLodWanted

open MathlibExt.Biology.PopulationGenetics.HardyWeinberg

end WantedExt.Biology.SingleMarkerIBDLodWanted
