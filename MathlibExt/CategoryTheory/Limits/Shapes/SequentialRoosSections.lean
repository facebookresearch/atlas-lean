/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Authors: @toskua -/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne

/-!
# Sections of a sequential Roos difference

Chosen sections of the bonding maps of an inverse sequence give a section
of its identity-minus-shift map on the countable product. The construction
uses only finite recursion at each coordinate. It applies in any
preadditive category and does not require a limit or a homology comparison.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory Opposite

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasCountableProducts C]
  (A : ℕᵒᵖ ⥤ C)
  (s : ∀ n : ℕ, A.obj (op n) ⟶ A.obj (op (n + 1)))

/-- The nth solution coordinate of the equation `xₙ − tₙ xₙ₊₁ = yₙ`.
The initial coordinate is zero, and the successor coordinate uses the
chosen section of the original bonding map. -/
def sequentialRoosSectionCoordinate : ∀ n : ℕ,
    sequentialProduct A ⟶ A.obj (op n) :=
  Nat.rec (motive := fun n => sequentialProduct A ⟶ A.obj (op n)) 0
    (fun n f => (f - Pi.π (fun n : ℕ => A.obj (op n)) n) ≫ s n)

/-- The initial solution coordinate is the zero morphism. -/
@[simp]
theorem sequentialRoosSectionCoordinate_zero :
    sequentialRoosSectionCoordinate A s 0 = 0 := rfl

/-- Each solution coordinate depends on finitely many earlier product
coordinates and the original chosen sections. -/
theorem sequentialRoosSectionCoordinate_succ (n : ℕ) :
    sequentialRoosSectionCoordinate A s (n + 1) =
      (sequentialRoosSectionCoordinate A s n -
        Pi.π (fun n : ℕ => A.obj (op n)) n) ≫ s n := rfl

/-- The actual solution coordinates satisfy the original
identity-minus-shift equation. -/
theorem sequentialRoosSectionCoordinate_difference
    (hs : ∀ n : ℕ, s n ≫ A.map (homOfLE (Nat.le_succ n)).op = 𝟙 _)
    (n : ℕ) :
    sequentialRoosSectionCoordinate A s n -
        sequentialRoosSectionCoordinate A s (n + 1) ≫
          A.map (homOfLE (Nat.le_succ n)).op =
      Pi.π (fun n : ℕ => A.obj (op n)) n := by
  rw [sequentialRoosSectionCoordinate_succ, Category.assoc, hs,
    Category.comp_id]
  exact sub_sub_cancel _ _

/-- The countable product assembles the finite solution coordinates into
a section candidate for the original Roos difference. -/
def sequentialRoosSection : sequentialProduct A ⟶ sequentialProduct A :=
  Pi.lift (sequentialRoosSectionCoordinate A s)

/-- The assembled section retains its original nth solution coordinate. -/
@[reassoc (attr := simp)]
theorem sequentialRoosSection_π (n : ℕ) :
    sequentialRoosSection A s ≫ Pi.π (fun n : ℕ => A.obj (op n)) n =
      sequentialRoosSectionCoordinate A s n := by
  exact Pi.lift_π _ n

/-- Chosen sections of the bonding maps give a section of the literal
identity-minus-shift difference, with no limiting or vanishing premise. -/
theorem sequentialRoosSection_comp_difference
    (hs : ∀ n : ℕ, s n ≫ A.map (homOfLE (Nat.le_succ n)).op = 𝟙 _) :
    sequentialRoosSection A s ≫ sequentialDifference A = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  simp only [Category.assoc, sequentialDifference_π,
    Preadditive.comp_sub, sequentialRoosSection_π,
    sequentialRoosSection_π_assoc, Category.id_comp]
  exact sequentialRoosSectionCoordinate_difference A s hs n

/-- The Roos difference is epic whenever the original bonding maps have
chosen sections. The proof uses the actual constructed section. -/
theorem sequentialDifference_epi_of_sections
    (hs : ∀ n : ℕ, s n ≫ A.map (homOfLE (Nat.le_succ n)).op = 𝟙 _) :
    Epi (sequentialDifference A) := by
  constructor
  intro Z f g h
  have h' := congrArg (fun k => sequentialRoosSection A s ≫ k) h
  simpa only [← Category.assoc,
    sequentialRoosSection_comp_difference A s hs, Category.id_comp] using h'

end CategoryTheory.Limits
