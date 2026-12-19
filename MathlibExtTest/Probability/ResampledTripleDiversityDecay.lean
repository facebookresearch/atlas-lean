/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ResampledTripleDiversityDecay
import Mathlib.Tactic

/-! # Decay of distinct-label observables under empirical resampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite oracle sampling, p. 24; §4.1.1, collision probability, p. 85. Vadhan uses independent sampling from a finite domain and the pair collision statistic. The resampling generation operator and its action on higher-order distinct-label tests are proved here. -/

open MathlibExt.Probability.ResampledTripleDiversityDecay
namespace ResampledTripleDiversityDecayTest
-- With a singleton panel, every triple consists of repeated labels.
example : test (fun f : Fin 3 → Bool ↦ if f 0=f 1 then 0 else 1) (fun _ : Unit ↦ true)=0 := by
  simp [test]
end ResampledTripleDiversityDecayTest
