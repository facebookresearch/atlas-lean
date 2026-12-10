/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.LCAReconciliationLcaOptimal
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Domains.Biology.ComputationalBiology.GeneDuplicationTriples

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
open Cslib.Bioinformatics.Phylogenetics.Splits

attribute [instance] GeneTree.fintype SpeciesTree.fintype

end WantedExt.Biology.ComputationalBiology.GeneDuplicationTriplesWanted
