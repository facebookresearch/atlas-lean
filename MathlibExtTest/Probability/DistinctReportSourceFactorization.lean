/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DistinctReportSourceFactorization
import Mathlib.Tactic

/-! # Reconstructing independent sources after discarding ties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite sampling, pp. 24–25. Vadhan considers independent finite samples. This tie-censored ordered observation and the reconstruction test are proved here. -/

open MathlibExt.Probability.DistinctReportSourceFactorization
namespace DistinctReportSourceFactorizationTest
example : fits (fun _ _ : Bool ↦ 1/2) (fun _ ↦ 1/2) (fun _ ↦ 1/2) (1/2) := by
  refine ⟨by norm_num,?_,?_,by norm_num,?_,?_⟩ <;>
    norm_num [Fintype.sum_bool,show (Finset.univ : Finset Bool)={false,true} by decide]
end DistinctReportSourceFactorizationTest
