/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Relation

/-!
# Bimodal product frames

A horizontal step acts in the first coordinate and fixes the second. A vertical
step acts in the second coordinate and fixes the first. These definitions apply
to arbitrary relations, so no seriality, reflexivity, or symmetry is assumed.
When the two component sets of worlds are nonempty, their product is nonempty.

Source: A. Kurucz, *Combining modal logics*, in *Handbook of Modal Logic* (2007),
[author's copy](https://kuag19.github.io/homepage/combi.pdf), §3, Definition 8,
and §3.3, pp. 16–17, for the commutativity and Church–Rosser properties.
-/

@[expose] public section

namespace Cslib.Modal.ProductFrame

variable {A B : Type*}

/-- A horizontal step follows the first component relation and fixes the second coordinate. -/
def Horizontal (r : A → A → Prop) (x y : A × B) : Prop :=
  r x.1 y.1 ∧ x.2 = y.2

/-- A vertical step fixes the first coordinate and follows the second component relation. -/
def Vertical (s : B → B → Prop) (x y : A × B) : Prop :=
  x.1 = y.1 ∧ s x.2 y.2

/-- A horizontal step followed by a vertical step reaches `y` from `x` exactly
when both component relations hold between their respective coordinates. -/
theorem horizontal_then_vertical_iff (r : A → A → Prop) (s : B → B → Prop)
    (x y : A × B) : (∃ z, Horizontal r x z ∧ Vertical s z y) ↔ r x.1 y.1 ∧ s x.2 y.2 := by
  constructor
  · rintro ⟨z, hxz, hzy⟩
    rcases hxz with ⟨hr, heqB⟩
    rcases hzy with ⟨heqA, hs⟩
    exact ⟨by simpa only [heqA] using hr, by simpa only [← heqB] using hs⟩
  · rintro ⟨hr, hs⟩
    exact ⟨(y.1, x.2), ⟨hr, rfl⟩, ⟨rfl, hs⟩⟩

/-- One horizontal and one vertical step can be taken in either order with the
same start and end worlds. The intermediate world need not be the same. -/
theorem horizontal_vertical_commute (r : A → A → Prop) (s : B → B → Prop)
    (x y : A × B) :
    (∃ z, Horizontal r x z ∧ Vertical s z y) ↔ ∃ z, Vertical s x z ∧ Horizontal r z y := by
  rw [horizontal_then_vertical_iff]
  constructor
  · rintro ⟨hr, hs⟩
    exact ⟨(x.1, y.2), ⟨rfl, hs⟩, ⟨hr, rfl⟩⟩
  · rintro ⟨z, hxz, hzy⟩
    rcases hxz with ⟨heqA, hs⟩
    rcases hzy with ⟨hr, heqB⟩
    exact ⟨by simpa only [← heqA] using hr, by simpa only [heqB] using hs⟩

/-- If a world has a horizontal successor `y` and a vertical successor `z`, then
`y` has a vertical step and `z` a horizontal step to a common world. This is the
Church–Rosser property for the two different coordinates. -/
theorem church_rosser {r : A → A → Prop} {s : B → B → Prop}
    {x y z : A × B} (h : Horizontal r x y) (v : Vertical s x z) :
    ∃ w, Vertical s y w ∧ Horizontal r z w := by
  rcases h with ⟨hr, heqB⟩
  rcases v with ⟨heqA, hs⟩
  refine ⟨(y.1, z.2), ⟨rfl, ?_⟩, ⟨?_, rfl⟩⟩
  · simpa only [heqB] using hs
  · simpa only [heqA] using hr

end Cslib.Modal.ProductFrame
