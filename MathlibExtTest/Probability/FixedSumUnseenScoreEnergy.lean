/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FixedSumUnseenScoreEnergy
import Mathlib.Tactic

/-! # Attainable second moments of a partially read bounded oracle

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, finite bounded oracle averages, p. 24; §3.5.4, variance calculations, pp. 68–69. Vadhan estimates bounded oracle means and computes second moments. The sharp fixed-sum completion interval for unread scores is proved here. -/

open MathlibExt.Probability.FixedSumUnseenScoreEnergy
namespace FixedSumUnseenScoreEnergyTest
-- The partially filled coordinate contributes its square rather than its full mass.
example : energy (![1,1/2] : Fin 2 → ℝ)=5/4 := by norm_num [energy,Fin.sum_univ_two]
end FixedSumUnseenScoreEnergyTest
