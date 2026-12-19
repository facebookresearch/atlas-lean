/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Fin.VecNotation

/-!
# The infinite dihedral group is infinite

The group `⟨a, b ∣ a², abab⟩` given by two generators and the relators `a²` and `abab` is
infinite; it is the infinite dihedral group.

Sending `a` to the reflection `sr 0` and `b` to the rotation `r 1` of `DihedralGroup 0` kills
both relators, so von Dyck's theorem (`PresentedGroup.toGroup`) gives a homomorphism from the
presented group to `DihedralGroup 0`. It sends `bⁿ` to `r n`, and these are distinct for distinct
integers `n`, so the powers of `b` are distinct.

## Main results

* `DihedralGroup.infinite_presentedGroup_dihedral`

## References

* J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), Chapter 2, Exercise 2-6(b),
  p. 42, https://www.jmilne.org/math/CourseNotes/GT.pdf.
-/

@[expose] public section

namespace DihedralGroup

/-- **The infinite dihedral group is infinite.** The group presented by the generators
`a = FreeGroup.of 0` and `b = FreeGroup.of 1` and the relators `a²` and `abab` is infinite.

Source: posed as an exercise in J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025),
Chapter 2, Exercise 2-6(b), p. 42, https://www.jmilne.org/math/CourseNotes/GT.pdf; the proof is
derived here. -/
theorem infinite_presentedGroup_dihedral :
    Infinite (PresentedGroup ({FreeGroup.of 0 ^ 2,
      FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1} :
        Set (FreeGroup (Fin 2)))) := by
  let g : Fin 2 → DihedralGroup 0 := ![sr 0, r 1]
  have h : ∀ x ∈ ({FreeGroup.of 0 ^ 2,
      FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1} :
        Set (FreeGroup (Fin 2))), FreeGroup.lift g x = 1 := by
    rintro x (rfl | rfl) <;> simp [g, sq]
  refine Infinite.of_injective (fun n : ℤ => (PresentedGroup.of (1 : Fin 2)) ^ n)
    fun m n hmn => ?_
  have := congrArg (PresentedGroup.toGroup h) hmn
  simpa [g, r_one_zpow] using this

end DihedralGroup
