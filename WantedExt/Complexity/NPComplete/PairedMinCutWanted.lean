/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PairedMinCut
import Batteries.Util.ProofWanted

/-!
# NP-hardness of minimum multiple s-t cut

This is the decision version: the input includes a bound on the total crossing
weight, and one vertex must be chosen from every pair. The restriction to
nonnegative integer weights already includes the unit-weight hardness reduction.

## References

* W. Pan, D. Gong, D. Sun, and H. Luo, *HICANCER: accurate and complete cancer
  genome phasing with Hi-C reads*, Scientific Reports 11 (2021), 6609,
  Methods, Definition 1 and Theorem 1.
-/

namespace CSLibExt.Complexity.NPComplete.PairedMinCut

/-- Minimum multiple s-t cut is NP-hard under canonical polynomial-time many-one reductions. -/
public theorem_wanted pairedMinCut_npHard : Cslib.Complexity.NPHard pairedMinCutDec

end CSLibExt.Complexity.NPComplete.PairedMinCut
