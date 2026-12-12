/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.IncommensurateBlockProfileRigidity
import Mathlib.Tactic

open InformationTheory

-- On six bins the block scale and the mass of the last bin are determined.
example (p : ℕ → ℝ) (r s : ℝ) (spos : 0<s) (pos : 0<p 0)
    (pairs : ∀ j<3, p (2*j+1)=r*p (2*j)) (blocks : ∀ j<3, p (3+j)=s*p j) :
    s=r^3 ∧ p 5=p 0*r^5 := by
  have h := ((incommensurate_block_profile_rigidity 3 r s spos p pos).1
    (by decide)).mp ⟨pairs,blocks⟩
  exact ⟨h.1,h.2 5 (by decide)⟩
