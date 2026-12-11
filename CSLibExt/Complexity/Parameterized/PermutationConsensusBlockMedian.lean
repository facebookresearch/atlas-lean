/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus
public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Verifier

/-!
# Three-input block-interchange median belongs to NP

The decision language and problem statement follow L. Cunha, I. Sau and U. Souza,
*On the complexity of the median and closest permutation problems*,
arXiv:2311.17224 v1, Sections 2 and 4 (doi:10.1186/s13015-024-00269-z).
This formal verifier checks a cubic-size certificate using the concrete bit encoding.
It does not use a distance algorithm or iterate up to the input budget.
-/

public section

open MetaMathlibExt.ComplexityTheory

namespace Cslib.Complexity.PermutationConsensus

open BlockMedianInternal.Machine

/-- **Block-interchange median of three permutations is in NP.**
The fixed slice of BLOCK-INTERCHANGE MEDIAN at three inputs belongs to NP.

Source: L. Cunha, I. Sau and U. Souza, "On the parameterized complexity of the median and closest
problems under some permutation metrics", Algorithms Mol. Biol. 19 (2024),
doi:10.1186/s13015-024-00269-z, Theorem 4.1 (states that Block-interchange Median is NP-complete
even when the input consists of three permutations; this declaration states only membership in NP).
-/
theorem blockMedianThree_mem_NP :
    language (.moves .blockInterchange) .median (some 3) ∈ NP := by
  use Polynomial.C 1000 * (Polynomial.X + 1) ^ 3, fun q => MachineSpec.check q.1 q.2
  refine ⟨MainMachine.check_polytime, ?_⟩
  intro x
  simpa [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow] using
    MachineAdequacy.bounded_witness_iff x

end Cslib.Complexity.PermutationConsensus
