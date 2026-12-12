/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RepeatedSiteWalkHistograms
import Mathlib.Tactic

/-! # Unordered three-site observations with one repetition

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite transitions, pp. 35–37. Vadhan describes finite walk transitions. The partially observed triple counts and edgewise flow ambiguity are derived here. -/

namespace RepeatedSiteWalkHistogramsTest
open MathlibExt.Probability.RepeatedSiteWalkHistograms
example : repeated (fun _ : Bool ↦ 1/2) (fun _ _ ↦ 1/4) false true = 3/8 := by
  norm_num [repeated]
end RepeatedSiteWalkHistogramsTest
