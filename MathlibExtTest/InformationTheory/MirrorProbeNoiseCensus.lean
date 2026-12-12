/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.MirrorProbeNoiseCensus
import Mathlib.Tactic

/-! # Mirror-pair census from noisy distance probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures the fraction of differing coordinates. The paired probes and their noisy distance-moment reconstruction are derived here. -/

namespace MirrorProbeNoiseCensusTest
open MathlibExt.InformationTheory.MirrorProbeNoiseCensus
example : moments 3 1 2 1 (1/4) = (5,3) := by norm_num [moments]
end MirrorProbeNoiseCensusTest
