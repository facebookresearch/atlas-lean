/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HammingProbePairMoments
import Mathlib.Tactic

/-! # Pair moments from low-weight Hamming probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, coordinate words and Hamming distance, pp. 132–134; §3.5.4, pair moments, pp. 68–69. Vadhan defines substitution distance and expands sampled second moments. The low-weight probe reconstruction is proved here. -/

open MathlibExt.InformationTheory.HammingProbePairMoments
namespace HammingProbePairMomentsTest
-- The one-bit probe at true matches the identity word on a Boolean alphabet.
example : dist id ({true} : Finset Bool)=0 := by
  norm_num [MathlibExt.InformationTheory.HammingProbePairMoments.dist,Fintype.sum_bool]
end HammingProbePairMomentsTest
