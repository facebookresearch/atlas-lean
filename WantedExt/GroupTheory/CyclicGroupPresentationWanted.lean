/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace MathlibExt.GroupTheory.CyclicGroupPresentationWanted

/-- **Presentation of a cyclic group.** For every natural number `n`, including zero, the group
`⟨x ∣ x^n⟩` with one generator and the single relator `x^n` is isomorphic to the additive group
`ℤ/nℤ`, written as `Multiplicative (ZMod n)`. Here `ZMod 0` is definitionally `ℤ`.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, summer semester 2022,
version of July 29, 2022, Example 1.2.19, first item (p. 25), with `0 ∈ ℕ` as on p. 5:
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted nonempty_mulEquiv_zmod (n : ℕ) :
    Nonempty (PresentedGroup ({FreeGroup.of () ^ n} : Set (FreeGroup Unit)) ≃*
      Multiplicative (ZMod n))

end MathlibExt.GroupTheory.CyclicGroupPresentationWanted
