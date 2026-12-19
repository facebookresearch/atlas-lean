/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnchorAgreementItineraries
import Mathlib.Tactic

/-! # Bias histories hidden by repeated anchor agreement

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, Theorem 2.21, p. 22. Vadhan uses independent repeated trials. The inverse-history count for agreement censoring at fixed survival rates is local. -/

namespace AnchorAgreementItinerariesTest
open MathlibExt.Probability.AnchorAgreementItineraries

example : accepts (1/4) [-(1/2),1/2] 0 ∧ accepts (1/4) [1/2,-(1/2)] 0 := by
  constructor
  · refine ⟨1/2,?_,?_,?_,?_,?_⟩ <;> norm_num [accepts,Set.mem_Ioo]
  · refine ⟨-(1/2),?_,?_,?_,?_,?_⟩ <;> norm_num [accepts,Set.mem_Ioo]

end AnchorAgreementItinerariesTest
