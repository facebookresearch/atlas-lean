/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FourPortLocalCorrectionCensus
import Mathlib.Tactic

/-! # Three-direction local-correction error counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.5.1, Algorithm 7.41, p. 244. Vadhan tests parities at shifted pairs of points. The simultaneous three-direction feasibility calculation is proved here. -/

namespace FourPortLocalCorrectionCensusTest
open MathlibExt.InformationTheory.FourPortLocalCorrectionCensus
example : tally (true,false,true,false) = ![1,2,4,0,4] := by decide
end FourPortLocalCorrectionCensusTest
