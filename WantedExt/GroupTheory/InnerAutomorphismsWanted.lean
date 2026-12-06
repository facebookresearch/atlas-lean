/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

namespace MathlibExt.GroupTheory.InnerAutomorphismsWanted

/-- **Inner automorphisms form a normal subgroup.** For any group `G`, automorphism `a`,
and element `g : G`, conjugating `MulAut.conj g` by `a` gives `MulAut.conj (a g)`.
Automorphisms multiply by composition, with the right factor applied first, and
`MulAut.conj g` sends `h` to `g * h * g⁻¹`. Consequently, the range of `MulAut.conj`
is a normal subgroup of `MulAut G`.

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
version 4.01 (2025), Chapter 3, “Automorphisms of groups”, p. 43. -/
public theorem_wanted conj_mul_inv_eq_and_range_conj_normal (G : Type*) [Group G] :
    (∀ (a : MulAut G) (g : G), a * MulAut.conj g * a⁻¹ = MulAut.conj (a g)) ∧
      (MulAut.conj (G := G)).range.Normal

end MathlibExt.GroupTheory.InnerAutomorphismsWanted
