/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWideFactorFamily

/-!
# Refining a covering family of wide disk points

Restrict each refined block from its chosen parent. The local points retain the
common base and agree on the refined intersections. If the refined blocks cover,
gluing them gives the same full point as gluing the original blocks.
-/

public noncomputable section

open CategoryTheory Limits
open scoped RingObj AddMonObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v w k l

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {K : Type k} {L : Type l} {B T : C} {R : I → C}
  [RingObj B] [∀ i, RingObj (R i)] (f : ∀ i, R i ⟶ B) [∀ i, IsRingHom (f i)]
  [HasEqualizer (𝟙 B * 𝟙 B) (0 : B ⟶ B)]
  [∀ i, HasEqualizer (𝟙 (R i) * 𝟙 (R i)) (0 : R i ⟶ R i)]

local notation "D" => firstOrderInfinitesimals
local notation "legs[" m "," V "]" => (fun i : V ↦ map (m (Subtype.val i)))
local notation "select[" a "," b "," u "]" =>
  WidePullback.lift (arrows := b) (WidePullback.base a)
    (fun i ↦ WidePullback.π a (u i)) (fun i ↦ WidePullback.π_arrow a (u i))

section Projection

variable (blocks : K → Set I)
  [∀ a : K, HasWidePullback (D B) (fun i : blocks a ↦ D (R i.val)) legs[f,blocks a]]
  [∀ a b : K, HasWidePullback (D B) (fun i : (blocks a ∩ blocks b : Set I) ↦ D (R i.val))
    legs[f,(blocks a ∩ blocks b : Set I)]]
  [HasWidePullback (D B) (fun i : I ↦ D (R i)) (fun i : I ↦ map (f i))]
  (cover : ∀ i, ∃ a, i ∈ blocks a)

private theorem gluedProjection (d : DiskWideFactorFamilyData f blocks T) (a : K) (i : blocks a) :
    (diskWideFactorFamilyEquiv f blocks cover).symm d ≫ WidePullback.π (fun i ↦ map (f i)) i.val =
      d.point a ≫ WidePullback.π legs[f,blocks a] i := by
  let E := diskWideFactorFamilyEquiv (T := T) f blocks cover
  have he := congrArg (fun z : DiskWideFactorFamilyData f blocks T ↦ z.point a)
    (E.apply_symm_apply d)
  have h := (diskWideFactorFamilyEquiv_point f blocks cover (E.symm d) a).symm.trans he
  have hp := congrArg (· ≫ WidePullback.π legs[f,blocks a] i) h
  simpa only [Category.assoc, WidePullback.lift_π] using hp

end Projection

variable (blocks : K → Set I) (refined : L → Set I)
  [∀ a : K, HasWidePullback (D B) (fun i : blocks a ↦ D (R i.val)) legs[f,blocks a]]
  [∀ a b : K, HasWidePullback (D B) (fun i : (blocks a ∩ blocks b : Set I) ↦ D (R i.val))
    legs[f,(blocks a ∩ blocks b : Set I)]]
  [∀ a : L, HasWidePullback (D B) (fun i : refined a ↦ D (R i.val)) legs[f,refined a]]
  [∀ a b : L, HasWidePullback (D B) (fun i : (refined a ∩ refined b : Set I) ↦ D (R i.val))
    legs[f,(refined a ∩ refined b : Set I)]]
  (parent : L → K) (sub : ∀ a, refined a ⊆ blocks (parent a))

/-- Restrict each refined block by the native wide lift of its inclusion into the parent
block. This keeps the old common base and restricts the old overlap equations. -/
def diskWideFactorFamilyRefine (d : DiskWideFactorFamilyData f blocks T) :
    DiskWideFactorFamilyData f refined T where
  base := d.base
  point a := d.point (parent a) ≫
    select[legs[f,blocks (parent a)],legs[f,refined a],Set.inclusion (sub a)]
  overBase a := by
    simp only [Category.assoc, WidePullback.lift_base, d.overBase]
  overlap a b := by
    apply WidePullback.hom_ext legs[f,(refined a ∩ refined b : Set I)]
    · intro i
      let j : (blocks (parent a) ∩ blocks (parent b) : Set I) :=
        ⟨i.val, sub a i.property.1, sub b i.property.2⟩
      have h := congrArg
        (· ≫ WidePullback.π legs[f,(blocks (parent a) ∩ blocks (parent b) : Set I)] j)
        (d.overlap (parent a) (parent b))
      simpa only [Category.assoc, WidePullback.lift_π] using h
    · simp only [Category.assoc, WidePullback.lift_base, d.overBase]

variable [HasWidePullback (D B) (fun i : I ↦ D (R i)) (fun i : I ↦ map (f i))]
  (cover : ∀ i, ∃ a, i ∈ blocks a) (cover' : ∀ i, ∃ a, i ∈ refined a)

/-- The original inverse descent maps glue to the same full point before and after a
covering refinement. In particular they preserve the common base for empty covers. -/
theorem diskWideFactorFamilyEquiv_symm_refine (d : DiskWideFactorFamilyData f blocks T) :
    (diskWideFactorFamilyEquiv f refined cover').symm
        (diskWideFactorFamilyRefine f blocks refined parent sub d) =
      (diskWideFactorFamilyEquiv f blocks cover).symm d := by
  apply WidePullback.hom_ext (fun i : I ↦ map (f i))
  · intro i
    obtain ⟨a, ha⟩ := cover' i
    rw [gluedProjection f refined cover' _ a (⟨i, ha⟩ : refined a),
      gluedProjection f blocks cover _ (parent a) (⟨i, sub a ha⟩ : blocks (parent a))]
    simp only [diskWideFactorFamilyRefine, Category.assoc, WidePullback.lift_π]
  · rw [diskWideFactorFamilyEquiv_symm_base, diskWideFactorFamilyEquiv_symm_base]
    rfl

end CategoryTheory.firstOrderInfinitesimals
