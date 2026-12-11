/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ClonedVertexExpansionProfile
import Mathlib.Tactic

/-! # Neighborhood profiles after unequal vertex cloning

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.1.1, Definitions 4.1 and 4.3, pp. 81–82; §4.5, Problem 4.7, p. 124. Vadhan considers expansion at a prescribed input size. This result computes the exact support layers after a nonuniform blow-up of the left vertices; it does not delete incidences or transfer a spectral bound. -/

open MathlibExt.Combinatorics.ClonedVertexExpansionProfile Finset
namespace ClonedVertexExpansionProfileTest
-- Two copies of false and one of true: a two-clone sample can show only false,
-- but cannot show only true. Testing just the number of types misses this asymmetry.
private def tag (i : Fin 3) : Bool := i==2
example : (pool tag {false}).card=2 ∧ (pool tag {true}).card=1 := by decide +kernel
end ClonedVertexExpansionProfileTest
