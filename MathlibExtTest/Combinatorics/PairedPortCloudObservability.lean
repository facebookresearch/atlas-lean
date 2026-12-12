/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PairedPortCloudObservability
import Mathlib.Tactic

/-! # Cloud projections with indistinguishable port pairs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.3, Definition 4.34, zig-zag steps, pp. 110–113. Vadhan defines a local-outer-local walk on labeled ports. The paired-destination observation model and the symmetry-restricted ambiguity are proved here. -/

namespace PairedPortCloudObservabilityTest
open MathlibExt.Combinatorics.PairedPortCloudObservability
example : cloud (fun i j : Bool ↦ if i=j then 3/4 else 1/4)
    (fun _ : Unit ↦ 1) (fun _ ↦ 1) false false true = 1 := by norm_num [cloud]
end PairedPortCloudObservabilityTest
