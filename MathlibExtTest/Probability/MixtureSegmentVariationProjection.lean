/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.MixtureSegmentVariationProjection
import Mathlib.Tactic

/-! # Closest point on a mixture segment in variation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, mixtures, pp. 173–174. Vadhan defines statistical difference and discusses convex combinations of flat laws. The segment minimization and endpoint certificates are proved here. -/

open MathlibExt.Probability.MixtureSegmentVariationProjection
namespace MixtureSegmentVariationProjectionTest
-- In a binary mixture between point masses a fair target is attained at weight one half.
example : loss (fun b : Bool ↦ if b then 1 else 0) (fun b ↦ if b then 0 else 1)
    (fun _ ↦ 1/2) (1/2)=0 := by norm_num [loss,Fintype.sum_bool]
end MixtureSegmentVariationProjectionTest
