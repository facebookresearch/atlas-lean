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
# Hardness of grouped-edge reachability outputs

The output problems ask for a minimum-cardinality complete selection when the groups are
matchings, or for a list of all selections that attain a valid fractional threshold. Both
forms use a strict group budget. In the optimization response, the leading bit is true exactly
when the input graph is well formed, its groups are matchings, and a selection qualifies. In the
enumeration response, it is true exactly when the input graph is well formed, the threshold has
`0 < q` and `p ≤ q`, and a selection qualifies. The decision forms are stated separately.

## References

* E. Pitkänen, P. Jouhten, and J. Rousu, *Inferring branching pathways in genome-scale metabolic
  networks*, BMC Systems Biology 3 (2009), 103, Methods, Lemma 1 and Corollary 1.
  This abstract reachability model counts paths of length zero, unlike the transfer score in the
  source; the hardness construction has disjoint seed and target sets, so the convention is moot
  on those instances.
-/

namespace CSLibExt.Complexity.NPComplete.AtomTransferPathway

/-- Complete coverage is NP-hard even when every edge group is a matching. -/
public theorem_wanted completeMatching_npHard : Cslib.Complexity.NPHard completeMatchingDec

/-- Deciding if a threshold can be reached within the group budget is NP-hard. -/
public theorem_wanted threshold_npHard : Cslib.Complexity.NPHard thresholdDec

/-- Finding a minimum complete selection of matching groups and enumerating all qualifying
threshold selections are both NP-hard. Here NP-hardness of a function problem means that for any
correct full-output oracle, every language in NP reduces in polynomial time to one oracle call
and a test of its leading answer bit. The optimization oracle must return an actual minimum
selection; the enumeration oracle must return the complete list, not a single witness. -/
public theorem_wanted groupedEdgeOutputProblems_npHard :
    (∀ solve : List Bool → List Bool,
      (∀ input, CompleteMatchingOutput input (solve input)) →
        Cslib.Complexity.NPHard (fun input => (solve input).headD false)) ∧
    (∀ solve : List Bool → List Bool,
      (∀ input, ThresholdEnumerationOutput input (solve input)) →
        Cslib.Complexity.NPHard (fun input => (solve input).headD false))

end CSLibExt.Complexity.NPComplete.AtomTransferPathway
