/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SquarefreeOrientationSharingMeter
import Mathlib.Tactic

/-! # Intermittently shared orientation on a walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, p. 36. Vadhan describes a walk by successive transitions. Symmetrizing segment directions before reading a Fourier component introduces an intermittent shared direction here. -/

namespace SquarefreeOrientationSharingMeterTest
open MathlibExt.Probability.SquarefreeOrientationSharingMeter

example : meter (fun _ : Fin 4 ↦ 0) (fun _ ↦ 1/4) 1 0 1 2 3 ≠
    meter (fun _ : Fin 4 ↦ 0) (fun _ ↦ 1/2) (1/4) 0 1 2 3 := by norm_num [meter]

end SquarefreeOrientationSharingMeterTest
