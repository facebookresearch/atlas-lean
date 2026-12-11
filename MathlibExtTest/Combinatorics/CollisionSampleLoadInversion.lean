/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CollisionSampleLoadInversion
import Mathlib.Tactic

/-! # Recovering load counts from subset collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and dictionary example, pp. 66–67. Vadhan examines collisions between hash values. Here the hash assignment is fixed, all subset orders are available, and the aim is to recover load multiplicities rather than identify individual keys. -/

open MathlibExt.Combinatorics.CollisionSampleLoadInversion
namespace CollisionSampleLoadInversionTest
-- Loads one and three yield three monochromatic pairs, one triple and two order-zero
-- bucket choices. The triple is confined to the unique bucket of load three.
private def f (i : Bool) := if i then 3 else 1
example : samples f 0=2 ∧ samples f 2=3 ∧ samples f 3=1 ∧ bins f 3=1 := by decide +kernel
end CollisionSampleLoadInversionTest
