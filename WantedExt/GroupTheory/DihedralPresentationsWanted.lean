/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section

namespace MathlibExt.GroupTheory.DihedralPresentationsWanted

/-- The presentation `⟨a, b | aⁿ, b², baba⟩`, with generators `a = of 0`, `b = of 1`. -/
abbrev rotationReflectionGroup (n : ℕ) : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ n, FreeGroup.of 1 ^ 2,
    FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0} :
      Set (FreeGroup (Fin 2)))

/-- The presentation `⟨x, y | x², y², (xy)ⁿ⟩`, with generators `x = of 0`, `y = of 1`. -/
abbrev twoReflectionsGroup (n : ℕ) : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2,
    (FreeGroup.of 0 * FreeGroup.of 1) ^ n} : Set (FreeGroup (Fin 2)))

/-- For `n ≥ 3`, the dihedral group of order `2n` has the presentations
`⟨a, b | aⁿ, b², baba⟩` and `⟨x, y | x², y², (xy)ⁿ⟩`. The respective isomorphisms send
`a ↦ r 1`, `b ↦ sr 0` and `x ↦ sr 0`, `y ↦ sr 1`. The elements
`1, a, …, aⁿ⁻¹, b, ab, …, aⁿ⁻¹b` in the first presentation are pairwise distinct.
Here the page's `sᵢ` is Mathlib's `DihedralGroup.sr i`; its multiplication convention agrees
with the page. Both isomorphisms are written from the presented group to `DihedralGroup n`
so that the prescribed generator images are explicit.

Sources: J. S. Milne, *Group Theory*, version 4.01 (November 6, 2025), Chapter 2,
Example 2.9 and Exercise 2-6(a), https://www.jmilne.org/math/CourseNotes/GT.pdf;
Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester
2022 (version of July 29, 2022), Example 1.2.20,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted dihedralPresentations (n : ℕ) (hn : 3 ≤ n) :
    ∃ (f : rotationReflectionGroup n ≃* DihedralGroup n)
      (g : twoReflectionsGroup n ≃* DihedralGroup n),
      f (PresentedGroup.of 0) = DihedralGroup.r 1 ∧
      f (PresentedGroup.of 1) = DihedralGroup.sr 0 ∧
      g (PresentedGroup.of 0) = DihedralGroup.sr 0 ∧
      g (PresentedGroup.of 1) = DihedralGroup.sr 1 ∧
      Function.Injective (fun p : Fin n × Fin 2 =>
        (PresentedGroup.of 0 : rotationReflectionGroup n) ^ p.1.val *
          PresentedGroup.of 1 ^ p.2.val)

end MathlibExt.GroupTheory.DihedralPresentationsWanted
