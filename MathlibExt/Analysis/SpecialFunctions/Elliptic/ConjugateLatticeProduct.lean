/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.ConjugateLattice
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariantDeterminesHomothety

/-!
# Complex conjugation on the `j`-invariants of products of lattices

`conj j(𝔞𝔟) = j(𝔞̄𝔟̄)` for lattices `𝔞`, `𝔟` whose product is a lattice
(`PeriodPair.conj_jInvariant_of_lattice_eq_mul`): conjugation is a ring automorphism of `ℂ`, so
it maps `𝔞𝔟` to `𝔞̄𝔟̄`, and it conjugates `j` (`PeriodPair.jInvariant_conj`).

For proper ideals `𝔞` and `𝔟` of an imaginary quadratic order, this identity is one step towards
the statement that complex conjugation inverts the action `[𝔞] j(𝔟) = j(𝔞⁻¹𝔟)` of the class group
on CM `j`-invariants (Sutherland, Lecture 17, §17.4, p. 5). The other steps, such as
`𝔞𝔞̄ = N(𝔞)𝒪` (Lecture 17, Theorem 17.10, p. 4), are not part of this module.

## References

* A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 17, §17.4,
  and Lecture 15, Definition 15.2.
-/

@[expose] public section

open scoped Pointwise

namespace PeriodPair

/-- **Complex conjugation on the `j`-invariants of products.** Let `𝔞` and `𝔟` be the lattices of
period pairs `A` and `B`, and `𝔞̄` and `𝔟̄` their complex conjugates, the lattices of `A.conj` and
`B.conj`. Let `L₁` be a period pair with lattice the product `𝔞𝔟`, and `L₂` one with lattice
`𝔞̄𝔟̄`. Then `conj j(𝔞𝔟) = j(𝔞̄𝔟̄)`.

Source: A. V. Sutherland, *18.783 Elliptic Curves*, MIT OpenCourseWare, Fall 2025, Lecture 15,
Definition 15.2, p. 3 (the `j`-invariant of a lattice); the conjugation is written out here. -/
theorem conj_jInvariant_of_lattice_eq_mul {A B L₁ L₂ : PeriodPair}
    (h₁ : L₁.lattice = A.lattice * B.lattice)
    (h₂ : L₂.lattice = A.conj.lattice * B.conj.lattice) :
    starRingEnd ℂ L₁.jInvariant = L₂.jInvariant := by
  -- the lattice of `M̄` is the conjugate of that of `M`
  have hmap : ∀ M : PeriodPair,
      M.conj.lattice = M.lattice.map (starRingEnd ℂ).toIntAlgHom.toLinearMap := by
    intro M
    ext x
    rw [mem_lattice_conj, Submodule.mem_map]
    constructor
    · intro hx; exact ⟨_, hx, by simp⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  have hlat : L₁.conj.lattice = L₂.lattice := by
    rw [hmap, h₁, Submodule.map_mul, h₂, hmap, hmap]
  rw [← jInvariant_conj]
  exact jInvariant_eq_iff_isHomothetic.mpr
    ⟨1, one_ne_zero, by rw [hlat]; exact (one_smul ℂ (L₂.lattice : Set ℂ)).symm⟩

end PeriodPair
