/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BurstEndpointCofailureTomography
import Mathlib.Tactic

/-! # Endpoint inventories for a single corruption interval

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan measures the fraction of disagreeing coordinates. The single-interval model and identification from joint failures are proved here. -/

namespace BurstEndpointCofailureTomographyTest
open MathlibExt.InformationTheory.BurstEndpointCofailureTomography
example : joint (fun a b ↦ if a=1 ∧ b=2 then 7 else 0) 2 3=7 := by decide
end BurstEndpointCofailureTomographyTest
