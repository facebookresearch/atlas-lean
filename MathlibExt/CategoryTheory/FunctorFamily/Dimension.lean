/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Order.Bounds.Basic

/-!
# Support and dimension of a family of functors

An indexed family of actual functors has support in the degrees where some
object is sent to a nonzero object. Exact dimension is uniform vanishing
above a degree together with such a witness in that degree. No additivity,
zero object, resolution, or identification of a degree-zero functor is needed.

The support and zero-family predicates need no order. Vanishing and exact
dimension use only an `LT` relation. Monotonicity of the upper bound uses a
preorder; two-degree trichotomy suffices for uniqueness, while a linear
order gives both uniqueness and the greatest-support characterization. For an
arbitrary partial order, two incomparable supported degrees can both satisfy
the vanishing-above condition, so uniqueness is not asserted.

A degreewise natural isomorphism is an isomorphism of the actual functors,
not merely an equality or correspondence of their object values. The zero
family satisfies every upper bound and has no exact dimension.
-/

@[expose] public section

universe uι uC vC uD vD

namespace CategoryTheory.FunctorFamily

open CategoryTheory.Limits

variable {ι : Type uι} {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D]

/-- Degrees admitting an actual object with nonzero image under the functor. -/
def support (F : ι → C ⥤ D) : Set ι :=
  {i | ∃ X : C, ¬ IsZero ((F i).obj X)}

/-- Every object is sent to a zero object by every functor in the family. -/
def IsZeroFamily (F : ι → C ⥤ D) : Prop :=
  ∀ i : ι, ∀ X : C, IsZero ((F i).obj X)

variable {F G : ι → C ⥤ D}

/-- Being outside the support is uniform vanishing at that degree. -/
theorem not_mem_support_iff (F : ι → C ⥤ D) {i : ι} :
    i ∉ support F ↔ ∀ X : C, IsZero ((F i).obj X) := by
  classical
  constructor
  · intro hi X
    by_contra hX
    exact hi ⟨X, hX⟩
  · intro hi hmem
    obtain ⟨X, hX⟩ := hmem
    exact hX (hi X)

/-- Empty support characterizes a pointwise zero family. -/
theorem support_eq_empty_iff (F : ι → C ⥤ D) :
    support F = ∅ ↔ IsZeroFamily F := by
  constructor
  · intro h i
    apply (not_mem_support_iff F).mp
    rw [h]
    simp
  · intro h
    ext i
    constructor
    · intro hi
      obtain ⟨X, hX⟩ := hi
      exact hX (h i X)
    · intro hi
      exact False.elim hi

/-- Support is invariant under a natural isomorphism in every degree. -/
theorem support_natIso (e : ∀ i : ι, F i ≅ G i) :
    support F = support G := by
  ext i
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨X, ?_⟩
    intro hG
    exact hX (((e i).app X).isZero_iff.mpr hG)
  · rintro ⟨X, hX⟩
    refine ⟨X, ?_⟩
    intro hF
    exact hX (((e i).app X).isZero_iff.mp hF)

/-- The pointwise zero condition is invariant under degreewise natural isomorphisms. -/
theorem isZeroFamily_natIso_iff (e : ∀ i : ι, F i ≅ G i) :
    IsZeroFamily F ↔ IsZeroFamily G := by
  rw [← support_eq_empty_iff F, ← support_eq_empty_iff G, support_natIso e]

section LT

variable [LT ι]

/-- All functors above `n` send every object to a zero object. -/
def VanishesAbove (F : ι → C ⥤ D) (n : ι) : Prop :=
  ∀ i : ι, n < i → ∀ X : C, IsZero ((F i).obj X)

/-- Uniform vanishing above `n` with an actual nonzero witness in degree `n`. -/
def HasDimension (F : ι → C ⥤ D) (n : ι) : Prop :=
  VanishesAbove F n ∧ n ∈ support F

/-- The uniform upper-bound condition is invariant under degreewise natural isomorphisms. -/
theorem vanishesAbove_natIso_iff (e : ∀ i : ι, F i ≅ G i) (n : ι) :
    VanishesAbove F n ↔ VanishesAbove G n := by
  constructor
  · intro h i hi X
    exact ((e i).app X).isZero_iff.mp (h i hi X)
  · intro h i hi X
    exact ((e i).app X).isZero_iff.mpr (h i hi X)

/-- Exact dimension is invariant under degreewise natural isomorphisms. -/
theorem hasDimension_natIso_iff (e : ∀ i : ι, F i ≅ G i) (n : ι) :
    HasDimension F n ↔ HasDimension G n := by
  unfold HasDimension
  rw [vanishesAbove_natIso_iff e n, support_natIso e]

/-- A zero family satisfies every upper bound. -/
theorem IsZeroFamily.vanishesAbove (h : IsZeroFamily F) (n : ι) :
    VanishesAbove F n := by
  intro i _ X
  exact h i X

/-- A zero family has no exact dimension, since a top nonzero witness is absent. -/
theorem IsZeroFamily.not_hasDimension (h : IsZeroFamily F) (n : ι) :
    ¬ HasDimension F n := by
  intro hn
  obtain ⟨X, hX⟩ := hn.2
  exact hX (h n X)

/-- Two exact dimensions cannot be strictly ordered in this direction. -/
theorem HasDimension.not_lt {n m : ι} (hn : HasDimension F n)
    (hm : HasDimension F m) : ¬ n < m := by
  intro hnm
  obtain ⟨X, hX⟩ := hm.2
  exact hX (hn.1 m hnm X)

/-- Trichotomy for these two degrees already suffices for uniqueness. -/
theorem HasDimension.unique_of_trichotomy {n m : ι} (hn : HasDimension F n)
    (hm : HasDimension F m) (hcompare : n < m ∨ n = m ∨ m < n) : n = m := by
  rcases hcompare with hnm | hnm | hmn
  · exact False.elim (hn.not_lt hm hnm)
  · exact hnm
  · exact False.elim (hm.not_lt hn hmn)

end LT

section Preorder

variable [Preorder ι]

/-- Increasing an upper bound preserves uniform vanishing. -/
theorem VanishesAbove.mono {n m : ι} (h : VanishesAbove F n) (hnm : n ≤ m) :
    VanishesAbove F m := by
  intro i hi X
  exact h i (lt_of_le_of_lt hnm hi) X

end Preorder

section LinearOrder

variable [LinearOrder ι]

/-- On a linear order, exact dimension is the greatest degree in the support. -/
theorem hasDimension_iff_isGreatest (F : ι → C ⥤ D) (n : ι) :
    HasDimension F n ↔ IsGreatest (support F) n := by
  classical
  constructor
  · rintro ⟨hvanish, hn⟩
    refine ⟨hn, ?_⟩
    intro i hi
    apply le_of_not_gt
    intro hni
    obtain ⟨X, hX⟩ := hi
    exact hX (hvanish i hni X)
  · rintro ⟨hn, hupper⟩
    refine ⟨?_, hn⟩
    intro i hi X
    by_contra hX
    have hmem : i ∈ support F := ⟨X, hX⟩
    exact (not_le_of_gt hi) (hupper hmem)

/-- A linearly indexed family has at most one exact dimension. -/
theorem HasDimension.unique {n m : ι} (hn : HasDimension F n)
    (hm : HasDimension F m) : n = m :=
  hn.unique_of_trichotomy hm (lt_trichotomy n m)

end LinearOrder

section ZeroMorphisms

variable [HasZeroMorphisms D]

/-- With target zero morphisms, support agrees with nonzero functors. -/
theorem mem_support_iff_not_isZero (F : ι → C ⥤ D) {i : ι} :
    i ∈ support F ↔ ¬ IsZero (F i) := by
  classical
  constructor
  · rintro ⟨X, hX⟩ hF
    apply hX
    rw [IsZero.iff_id_eq_zero]
    simpa only [NatTrans.id_app, zero_app] using
      congrArg (fun η : F i ⟶ F i => η.app X)
        (hF.eq_of_src (𝟙 (F i)) 0)
  · intro hF
    by_contra hi
    exact hF ((F i).isZero ((not_mem_support_iff F).mp hi))

end ZeroMorphisms

section ZeroFamily

variable [HasZeroObject D]

open ZeroObject

/-- The genuine family of constant functors at the chosen zero object. -/
noncomputable def zeroFamily : ι → C ⥤ D :=
  fun _ => (Functor.const C).obj (0 : D)

/-- Every image of the constant-zero family is a zero object. -/
theorem isZeroFamily_zeroFamily :
    IsZeroFamily (zeroFamily (ι := ι) (C := C) (D := D)) := by
  intro _ _
  exact isZero_zero D

/-- The actual constant-zero family has empty support. -/
@[simp] theorem support_zeroFamily :
    support (zeroFamily (ι := ι) (C := C) (D := D)) = ∅ :=
  (support_eq_empty_iff _).mpr isZeroFamily_zeroFamily

end ZeroFamily

end CategoryTheory.FunctorFamily
