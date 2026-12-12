/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PricedBucketKnockoutCertificates
import Mathlib.Tactic

/-! # Bucket deletion certificates for injective dictionaries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1.1, matching and distinct choices, pp. 15–16; §3.5.3, dictionary addresses, pp. 66–67. Vadhan discusses matchings and collision-free dictionary placement. Keys with address menus, priced deletions and the sharp robustness test are proved here. -/

open MathlibExt.Combinatorics.PricedBucketKnockoutCertificates
namespace PricedBucketKnockoutCertificatesTest
-- With both keys restricted to the same single live bucket no placement exists.
example : ¬survives (fun _ : Bool ↦ ({true} : Finset Bool)) ∅ := by
  rintro ⟨f,inj,ok⟩; have a := ok true; have b := ok false
  simp at a b; exact Bool.noConfusion (inj (a.trans b.symm))
end PricedBucketKnockoutCertificatesTest
