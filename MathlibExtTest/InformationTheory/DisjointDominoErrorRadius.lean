/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DisjointDominoErrorRadius
import Mathlib.Tactic

/-! # Common reports after disjoint adjacent-pair errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, relative Hamming distance, pp. 132–133; §5.5, random errors, p. 160. Vadhan measures the fraction of coordinates where words disagree. The adjacent-pair flip model and its common-report radius are proved here. -/

namespace DisjointDominoErrorRadiusTest
open MathlibExt.InformationTheory.DisjointDominoErrorRadius
example : boundary false [true,true,false,true] = [true,false,true,true,true] := by decide
end DisjointDominoErrorRadiusTest
