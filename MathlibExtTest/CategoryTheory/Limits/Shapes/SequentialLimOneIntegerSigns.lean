/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneParityNaturality
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitDifference
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Tactic

/-!
# Integer difference and parity signs

The constant integer tower with transition multiplication by two sends the constant product
vector one to minus one under the sequential difference. The vector three gives minus three.
The parity comparison preserves even coordinates and negates odd coordinates. For identity
transitions, actual identity sections make the difference epic and its cokernel zero.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace MathlibExtTest.SequentialLimOneIntegerSigns

private abbrev E := ModuleCat.{0} ℤ
private abbrev N : E := ModuleCat.of ℤ ℤ
private def twice : N ⟶ N := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)
private abbrev A : ℕᵒᵖ ⥤ E := Functor.ofOpSequence (X := fun _ => N) (fun _ => twice)
private def vector (c : ℤ) : N ⟶ sequentialProduct A :=
  Pi.lift (fun _ => ModuleCat.ofHom (c • LinearMap.id))
private def π (n : ℕ) : sequentialProduct A ⟶ N := Pi.π (fun n => A.obj (op n)) n

private theorem vector_projection (c : ℤ) (n : ℕ) :
    vector c ≫ π n = ModuleCat.ofHom (c • LinearMap.id) :=
  Pi.lift_comp_π _ n

private theorem difference_projection (c : ℤ) :
    vector c ≫ sequentialDifference A ≫ π 0 =
      ModuleCat.ofHom (c • LinearMap.id) -
        ModuleCat.ofHom (c • LinearMap.id) ≫ twice := by
  change vector c ≫ sequentialDifference A ≫ Pi.π (fun n => A.obj (op n)) 0 =
    ModuleCat.ofHom (c • LinearMap.id) - ModuleCat.ofHom (c • LinearMap.id) ≫ twice
  rw [sequentialDifference_π, Preadditive.comp_sub, vector_projection]
  rw [← Category.assoc, vector_projection]
  rw [Functor.ofOpSequence_map_homOfLE_succ]

example : (vector 1 ≫ sequentialDifference A ≫ π 0).hom 1 = -1 := by
  rw [difference_projection]
  change (1 : ℤ) - 1 * 2 = -1
  norm_num

example : (vector 3 ≫ sequentialDifference A ≫ π 0).hom 1 = -3 := by
  rw [difference_projection]
  change (3 : ℤ) - 3 * 2 = -3
  norm_num

private def parityVector : N ⟶ parityProduct A :=
  biprod.lift (Pi.lift (fun _ => 𝟙 N)) (Pi.lift (fun _ => 𝟙 N))

private theorem unsigned_odd : parityVector ≫ (parityProductIso A).hom ≫ π 1 = 𝟙 N := by
  change parityVector ≫ (parityProductIso A).hom ≫ Pi.π (fun n => A.obj (op n)) 1 = 𝟙 N
  rw [parityProductIso_hom_odd_π A 0]
  simp only [parityVector, ← Category.assoc, biprod.lift_snd, Pi.lift_comp_π]

private theorem signed_odd : parityVector ≫ (paritySignIso A).hom ≫ π 1 = -𝟙 N := by
  change parityVector ≫ (paritySignIso A).hom ≫ Pi.π (fun n => A.obj (op n)) 1 = -𝟙 N
  rw [paritySignIso_hom_odd_π A 0, Preadditive.comp_neg]
  simp only [parityVector, ← Category.assoc, biprod.lift_snd, Pi.lift_comp_π]

private theorem signed_even : parityVector ≫ (paritySignIso A).hom ≫ π 0 = 𝟙 N := by
  change parityVector ≫ (paritySignIso A).hom ≫ Pi.π (fun n => A.obj (op n)) 0 = 𝟙 N
  rw [paritySignIso_hom_even_π A 0]
  simp only [parityVector, ← Category.assoc, biprod.lift_fst, Pi.lift_comp_π]

example : (parityVector ≫ (parityProductIso A).hom ≫ π 1).hom 1 = 1 := by
  rw [unsigned_odd]
  rfl

example : (parityVector ≫ (paritySignIso A).hom ≫ π 1).hom 1 = -1 := by
  rw [signed_odd]
  rfl

example : (parityVector ≫ (paritySignIso A).hom ≫ π 0).hom 1 = 1 := by
  rw [signed_even]
  rfl

private abbrev I : ℕᵒᵖ ⥤ E := (Functor.const (ℕᵒᵖ)).obj N

example : IsZero (sequentialLimOne I) := by
  apply isZero_sequentialLimOne_of_sections I (fun _ => 𝟙 N)
  intro n
  simp only [Functor.const_obj_map, Category.id_comp]

end MathlibExtTest.SequentialLimOneIntegerSigns
