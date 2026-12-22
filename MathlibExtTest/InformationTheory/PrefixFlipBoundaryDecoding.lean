/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PrefixFlipBoundaryDecoding
import Mathlib.Tactic

/-! # Boundary coordinates for prefix-flip errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan treats ordinary symbol substitutions and distinguishability of observations. A whole prefix costs one here, so the relevant disagreements are in boundary rather than symbol coordinates. -/

open MathlibExt.InformationTheory.PrefixFlipBoundaryDecoding Finset
namespace PrefixFlipBoundaryDecodingTest
-- Two nested prefix complements cancel on their common part. Endpoints zero and two
-- therefore produce false,true,true, and two adjacent transitions recover the endpoints.
example : pattern {0,2} 0=false ∧ pattern {0,2} 1=true ∧ boundary 3 (pattern {0,2})={0,2} := by
  decide +kernel
end PrefixFlipBoundaryDecodingTest
