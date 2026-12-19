/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AffineDriftWordConsensus
import Mathlib.Tactic

/-! # Finite audit of decoding ambiguity under affine drift

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Hamming substitution ambiguity, pp. 132–134; Construction 5.14, pp. 139–140. Vadhan describes substitution decoding and polynomial evaluations. The affine-drift ambiguity criterion and two-site witnesses are proved here. -/

open MathlibExt.InformationTheory.AffineDriftWordConsensus
namespace AffineDriftWordConsensusTest
-- The line through (0,1) and (1,3) misses the third point (2,6).
example : agreementSites (Finset.univ : Finset (Fin 3)) (fun i ↦ (i.val : ℚ)) (![1,3,6]) 2 1={0,1} := by
  ext i; fin_cases i <;> norm_num [agreementSites]
end AffineDriftWordConsensusTest
