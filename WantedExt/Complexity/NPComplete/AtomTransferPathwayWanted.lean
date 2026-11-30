/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AtomTransferPathway
import Batteries.Util.ProofWanted

/-!
# Hardness of grouped-edge reachability

The decision forms ask whether a selection satisfying the strict group budget exists. The first
requires complete coverage and restricts the input groups to matchings. The second allows any
valid fractional coverage threshold and does not impose the matching restriction.

## References

* E. Pitkänen, P. Jouhten, and J. Rousu, *Inferring branching pathways in genome-scale metabolic
  networks*, BMC Systems Biology 3 (2009), 103, Methods, Lemma 1 and Corollary 1.
-/

namespace CSLibExt.Complexity.NPComplete.AtomTransferPathway

/-- Complete coverage is NP-hard even when every edge group is a matching. -/
public theorem_wanted completeMatching_npHard : Cslib.Complexity.NPHard completeMatchingDec

/-- Deciding if a threshold can be reached within the group budget is NP-hard. -/
public theorem_wanted threshold_npHard : Cslib.Complexity.NPHard thresholdDec

end CSLibExt.Complexity.NPComplete.AtomTransferPathway
