/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A finite group is presented by its multiplication table

Taking the underlying set of a finite group as generators and the words `abc⁻¹` with
`ab = c` as relators presents the group: the canonical homomorphism to the group is an
isomorphism, so the group is finitely presented.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.PresentedGroup

@[expose] public section

namespace MathlibExt.GroupTheory.FiniteGroupMultTablePresentationWanted

universe u

/-!
Source: J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025),
<https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 2, Example 2.11 (p. 37).

`multTableRelators G` is the relator set `R`: the words
`FreeGroup.of a * FreeGroup.of b * (FreeGroup.of c)⁻¹` in the free group on `G` with
`a * b = c` in `G`. The homomorphism out of `PresentedGroup R` is `PresentedGroup.toGroup`
with `f := id`, so it sends each generator `g` to `g` (see `PresentedGroup.toGroup.of`);
"is an isomorphism" is stated as `Function.Bijective`. Finite presentability is
`Group.IsFinitelyPresented`, which Mathlib also provides for every finite group through a
different presentation (`Group.IsFinitelyPresented.instOfFinite`).
-/

def multTableRelators (G : Type u) [Group G] : Set (FreeGroup G) :=
  { w | ∃ a b c : G, a * b = c ∧
    w = FreeGroup.of a * FreeGroup.of b * (FreeGroup.of c)⁻¹ }

theorem multTableRelators_vanish (G : Type u) [Group G] (r : FreeGroup G)
    (hr : r ∈ multTableRelators G) : FreeGroup.lift (id : G → G) r = 1 := by
  simp only [multTableRelators, Set.mem_ofPred_eq] at hr
  obtain ⟨a, b, c, hab, rfl⟩ := hr
  simp [FreeGroup.lift_apply_of, hab]

/-- **A finite group is presented by its multiplication table.** Let `G` be a finite group.
With `X = G` as generators and `R = multTableRelators G` as relators in the free group on
`X`, the canonical homomorphism `PresentedGroup R → G` sending each generator `g` to `g`
is bijective, hence an isomorphism; in particular `G` is finitely presented.

Source: J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025),
<https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 2, Example 2.11 (p. 37). -/
public theorem_wanted multTablePresentation_holds :
  ∀ (G : Type u) [Group G] [Finite G],
    Function.Bijective
      ⇑(PresentedGroup.toGroup (f := (id : G → G)) (multTableRelators_vanish G)) ∧
    Group.IsFinitelyPresented G

end MathlibExt.GroupTheory.FiniteGroupMultTablePresentationWanted
