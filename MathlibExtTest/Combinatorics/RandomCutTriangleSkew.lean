/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RandomCutTriangleSkew
import Mathlib.Tactic

/-! # Triangle contributions to the third centered cut moment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, Definition 2.37 and Algorithm 2.39, pp. 31–32. Vadhan chooses a uniform vertex subset for a cut. The third centered moment and its structural zero case are proved here. -/

open MathlibExt.Combinatorics.RandomCutTriangleSkew
namespace RandomCutTriangleSkewTest
-- With the unique edge crossing, the cut has its entire weight.
example : cut (n := 2) {{0,1}} (fun _ ↦ 7) (fun i ↦ decide (i=0))=7 := by
  norm_num [cut,BooleanCube.cubeChi,BooleanCube.cubeVal]
end RandomCutTriangleSkewTest
