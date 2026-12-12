/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryEquivalence

/-!
# Tests for equivalent conjunctive queries

Statement pin. Over a binary relation `R` (relation `0`): `edgeX = Q(x) :- R(x, y)` and
`edgeZ = Q(z) :- R(z, w)` are contained in each other, through homomorphisms in both directions,
and their heads correspond by a renaming. `diag = Q(x, x) :- R(x, x)` is contained in
`full = Q(x, y) :- R(x, y)` and not conversely, but no map one-to-one on `{x, y}` sends the head
of `full` onto the head of `diag`, so containment in one direction does not give a renaming.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryEquivalenceTests

open Cslib.Databases.ConjunctiveQueries

/-- Pin: heads of equivalent queries agree up to renaming. -/
theorem exists_injOn_head_pin : ∀ {Q Q' : CQ}, Contained Q Q' → Contained Q' Q →
    ∃ h : ℕ → ℕ, Q.head.map h = Q'.head ∧ Set.InjOn h {v | v ∈ Q.head} :=
  exists_injOn_head_of_contained_of_contained

/-- `Q(x) :- R(x, y)` with `x, y = 0, 1`. -/
def edgeX : CQ := ⟨[0], [(0, [0, 1])]⟩

/-- `Q(z) :- R(z, w)` with `z, w = 5, 6`. -/
def edgeZ : CQ := ⟨[5], [(0, [5, 6])]⟩

/-- The renaming `v ↦ v + 5`. -/
def shift : ℕ → ℕ := fun v => v + 5

/-- The renaming `v ↦ v - 5`. -/
def unshift : ℕ → ℕ := fun v => v - 5

/-- `edgeX` and `edgeZ` are contained in each other. -/
theorem edgeX_edgeZ : Contained edgeX edgeZ ∧ Contained edgeZ edgeX :=
  ⟨(contained_iff_hom edgeX edgeZ).mpr ⟨unshift, by unfold Hom; decide⟩,
    (contained_iff_hom edgeZ edgeX).mpr ⟨shift, by unfold Hom; decide⟩⟩

/-- The heads of `edgeX` and `edgeZ` correspond by a renaming. -/
example : ∃ h : ℕ → ℕ, edgeX.head.map h = edgeZ.head ∧ Set.InjOn h {v | v ∈ edgeX.head} :=
  exists_injOn_head_of_contained_of_contained edgeX_edgeZ.1 edgeX_edgeZ.2

/-- `Q(x, x) :- R(x, x)`. -/
def diag : CQ := ⟨[0, 0], [(0, [0, 0])]⟩

/-- `Q(x, y) :- R(x, y)`. -/
def full : CQ := ⟨[0, 1], [(0, [0, 1])]⟩

/-- `diag` is contained in `full`, through the homomorphism sending `x` and `y` to `x`. -/
example : Contained diag full :=
  (contained_iff_hom diag full).mpr ⟨fun _ => 0, by unfold Hom; decide⟩

/-- `full` is not contained in `diag`: a homomorphism from `diag` would send `x` to both `x` and
`y`. -/
example : ¬ Contained full diag := by
  rw [contained_iff_hom]
  rintro ⟨h, hhead, -⟩
  simp only [diag, full, List.map_cons, List.map_nil, List.cons.injEq] at hhead
  obtain ⟨h₀, h₁, -⟩ := hhead
  omega

/-- No map one-to-one on `{x, y}` sends the head `(x, y)` of `full` onto the head `(x, x)` of
`diag`: one-way containment does not give a renaming of heads. -/
example : ¬ ∃ h : ℕ → ℕ, full.head.map h = diag.head ∧ Set.InjOn h {v | v ∈ full.head} := by
  rintro ⟨h, hmap, hinj⟩
  simp [full, diag] at hmap
  have h01 : (0 : ℕ) = 1 := hinj (by simp [full]) (by simp [full]) (hmap.1.trans hmap.2.symm)
  omega

end Cslib.Databases.ConjunctiveQueryEquivalenceTests
