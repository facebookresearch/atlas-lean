/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.GraphMergeLoadAmbiguity
import Mathlib.Tactic

/-! # Load ambiguity from restricted bucket merges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, dictionary hashing, pp. 66–67; §3.6, Problem 3.6, pp. 75–76. Vadhan discusses dictionary addresses and asks about second frequency moments. The inverse problem using allowed bucket merges is proved here. -/

open MathlibExt.Combinatorics.GraphMergeLoadAmbiguity
namespace GraphMergeLoadAmbiguityTest
-- Loads 2 and 6 have the same merger gain as 3 and 4.
example : gain (fun b : Bool ↦ if b then 2 else 6) true false=
    gain (fun b : Bool ↦ if b then 3 else 4) true false := by norm_num [gain]
end GraphMergeLoadAmbiguityTest
