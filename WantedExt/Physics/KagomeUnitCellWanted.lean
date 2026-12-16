/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.KagomeTightBindingWanted

/-!
# Kagome three-site primitive cells

The existing kagome site set is indexed by integer Bravais-cell coordinates and one of three basis
labels. This module exposes the coordinate map and states that it is a bijection whose basis labels
are exactly the three equivalence classes under Bravais-lattice translations.

This is the three-sites-per-primitive-cell clause of the kagome model. It does not state its
nearest-neighbour graph, hopping operator, band structure, or finite Hückel restriction.

## Main definitions

* `KagomeCell`: an integer pair and a label in `Fin 3`.
* `kagomeBasisOffset`: the offsets `0`, `a₁ / 2`, and `-a₂ / 2`.
* `kagomePosition`: the corresponding point of the plane.
* `kagomeCellSite`: `kagomePosition` with codomain restricted to the existing `kagomeSites`.

## Main statement

* `kagome_threeSite_unitCell`: `kagomeCellSite` is bijective, and two coordinates differ by a
  Bravais-lattice translation exactly when their basis labels agree.

## References

* [D. L. Bergman, C. Wu and L. Balents, *Band touching from real-space topology in frustrated
  hopping models* (Fig. 1 and §II.A, pp. 2–3)][bergman2008band].
* [M. G. Yamada et al., *First-principles design of a half-filled flat band of the kagome lattice
  in two-dimensional metal-organic frameworks* (Fig. 1, pp. 1–2)][yamada2016kagome].
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Physics

/-- Integer Bravais-cell coordinates together with one of the three kagome basis labels. The two
integer coordinates are the coefficients of `a₁` and `a₂`, at indices `0` and `1` respectively.

Source: derived here for the three basis indices of [Bergman, Wu and Balents, *Band touching from
real-space topology in frustrated hopping models* (the paragraph after (3), p. 2)][bergman2008band].
-/
abbrev KagomeCell := (Fin 2 → ℤ) × Fin 3

/-- The three basis offsets of the kagome primitive cell, in label order: `0`, `a₁ / 2`, and
`-a₂ / 2`.

Source: derived here from the three translated triangular lattices in the current kagome model and
the unit-cell conventions of [Bergman, Wu and Balents, *Band touching from real-space topology in
frustrated hopping models* (Fig. 1, p. 2)][bergman2008band] and [Yamada et al., *First-principles
design of a half-filled flat band of the kagome lattice in two-dimensional metal-organic
frameworks* (Fig. 1, pp. 1–2)][yamada2016kagome]. -/
noncomputable def kagomeBasisOffset (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, (2⁻¹ : ℝ) • a₁, -(2⁻¹ : ℝ) • a₂]

/-- The kagome site with integer cell coordinates `c.1` and basis label `c.2`:
`c.1 0 • a₁ + c.1 1 • a₂ + kagomeBasisOffset a₁ a₂ c.2`.

Source: derived here from the three-sublattice kagome geometry in [Bergman, Wu and Balents,
*Band touching from real-space topology in frustrated hopping models* (Fig. 1 and §II.A,
pp. 2–3)][bergman2008band]. -/
noncomputable def kagomePosition (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (c : KagomeCell) :
    EuclideanSpace ℝ (Fin 2) :=
  c.1 0 • a₁ + c.1 1 • a₂ + kagomeBasisOffset a₁ a₂ c.2

/-- Every integer cell coordinate and basis label maps into the existing `kagomeSites` set.

Source: derived here by unfolding the three translated triangular lattices of the current kagome
model, whose geometry follows [Bergman, Wu and Balents, *Band touching from real-space topology in
frustrated hopping models* (Fig. 1, p. 2)][bergman2008band]. -/
theorem kagomePosition_mem (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (c : KagomeCell) :
    kagomePosition a₁ a₂ c ∈ kagomeSites a₁ a₂ := by
  rcases c with ⟨c, j⟩
  fin_cases j
  · refine Or.inl (Or.inl ⟨c 0, c 1, ?_⟩)
    simp [kagomePosition, kagomeBasisOffset]
  · refine Or.inl (Or.inr ⟨c 0 • a₁ + c 1 • a₂, ⟨c 0, c 1, rfl⟩, ?_⟩)
    simp [kagomePosition, kagomeBasisOffset]
  · refine Or.inr ⟨c 0 • a₁ + c 1 • a₂, ⟨c 0, c 1, rfl⟩, ?_⟩
    simp [kagomePosition, kagomeBasisOffset, sub_eq_add_neg]

/-- The coordinate map with codomain restricted to the existing kagome site set.

Source: derived here from `kagomePosition_mem`. -/
noncomputable def kagomeCellSite (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) :
    KagomeCell → kagomeSites a₁ a₂ :=
  fun c => ⟨kagomePosition a₁ a₂ c, kagomePosition_mem a₁ a₂ c⟩

/-- Changing integer cell coordinates without changing the basis label is a translation by the
Bravais lattice `triangularLattice a₁ a₂`.

Source: derived here from the integer-span definition of the Bravais lattice. -/
theorem kagomePosition_sub_mem_triangularLattice_of_basis_eq
    (a₁ a₂ : EuclideanSpace ℝ (Fin 2)) (c d : KagomeCell) (h : c.2 = d.2) :
    kagomePosition a₁ a₂ c - kagomePosition a₁ a₂ d ∈ triangularLattice a₁ a₂ := by
  refine ⟨c.1 0 - d.1 0, c.1 1 - d.1 1, ?_⟩
  simp only [kagomePosition, h, add_sub_add_right_eq_sub, sub_zsmul]
  module

open Classical in
/-- **Three sites per kagome primitive cell.** Let `a₁` and `a₂` have equal positive length `2ℓ`
and angle `120°`. Every point of the existing set `kagomeSites a₁ a₂` has a unique representation

`m • a₁ + n • a₂ + bⱼ`,

where `m n : ℤ`, `j : Fin 3`, and `(b₀, b₁, b₂) = (0, a₁ / 2, -a₂ / 2)`. Equivalently,
`kagomeCellSite a₁ a₂` is a bijection. Moreover, two such represented sites differ by a vector in
the Bravais lattice `triangularLattice a₁ a₂` if and only if their basis labels agree. Thus the
three basis labels are exactly the three translation classes, not merely three names for possibly
coincident sites.

Source: neither cited source proves either the integer-coordinate bijection or the translation-class
criterion. The three basis indices and shortest Bravais vectors come from [Bergman, Wu and Balents,
*Band touching from real-space topology in frustrated hopping models* (Fig. 1 and §II.A,
pp. 2–3)][bergman2008band], and the displayed unit cell comes from [Yamada et al.,
*First-principles design of a half-filled flat band of the kagome lattice in two-dimensional
metal-organic frameworks* (Fig. 1, pp. 1–2)][yamada2016kagome]. Both classification claims are
stated here only as a wanted target. -/
public theorem_wanted kagome_threeSite_unitCell {ℓ : ℝ} (hℓ : 0 < ℓ)
    {a₁ a₂ : EuclideanSpace ℝ (Fin 2)} (ha₁ : ‖a₁‖ = 2 * ℓ) (ha₂ : ‖a₂‖ = 2 * ℓ)
    (hangle : InnerProductGeometry.angle a₁ a₂ = 2 * Real.pi / 3) :
    Function.Bijective (kagomeCellSite a₁ a₂) ∧
      ∀ c d : KagomeCell,
        (kagomePosition a₁ a₂ c - kagomePosition a₁ a₂ d ∈ triangularLattice a₁ a₂ ↔
          c.2 = d.2)

end WantedExt.Physics
