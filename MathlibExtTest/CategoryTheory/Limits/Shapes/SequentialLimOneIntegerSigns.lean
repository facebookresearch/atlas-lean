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
  have hd : sequentialDifference A ≫ π 0 = π 0 - π 1 ≫ twice :=
    sequentialDifference_π A 0
  have h₀ := vector_projection c 0
  have h₁ := vector_projection c 1
  calc
    _ = vector c ≫ (π 0 - π 1 ≫ twice) :=
      congrArg (fun f : sequentialProduct A ⟶ N => vector c ≫ f) hd
    _ = vector c ≫ π 0 - vector c ≫ (π 1 ≫ twice) := Preadditive.comp_sub _ _ _
    _ = vector c ≫ π 0 - (vector c ≫ π 1) ≫ twice :=
      congrArg (fun f : N ⟶ N => vector c ≫ π 0 - f) (Category.assoc _ _ _).symm
    _ = _ := congrArg₂ (fun f g : N ⟶ N => f - g) h₀
      (congrArg (fun f : N ⟶ N => f ≫ twice) h₁)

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

private def evenProjection : parityEvenProduct A ⟶ N := Pi.π (parityEvenFamily A) 0
private def oddProjection : parityOddProduct A ⟶ N := Pi.π (parityOddFamily A) 0
private def evenFactor : N ⟶ parityEvenProduct A := Pi.lift (fun _ => 𝟙 N)
private def oddFactor : N ⟶ parityOddProduct A := Pi.lift (fun _ => 𝟙 N)

private theorem parity_odd_value :
    parityVector ≫ (biprod.snd : parityProduct A ⟶ parityOddProduct A) ≫
      oddProjection = 𝟙 N := by
  have h : parityVector ≫ (biprod.snd : parityProduct A ⟶ parityOddProduct A) =
      oddFactor := biprod.lift_snd _ _
  calc
    _ = (parityVector ≫ biprod.snd) ≫ oddProjection := (Category.assoc _ _ _).symm
    _ = oddFactor ≫ oddProjection := congrArg (fun f => f ≫ oddProjection) h
    _ = 𝟙 N := Pi.lift_comp_π _ 0

private theorem parity_even_value :
    parityVector ≫ (biprod.fst : parityProduct A ⟶ parityEvenProduct A) ≫
      evenProjection = 𝟙 N := by
  have h : parityVector ≫ (biprod.fst : parityProduct A ⟶ parityEvenProduct A) =
      evenFactor := biprod.lift_fst _ _
  calc
    _ = (parityVector ≫ biprod.fst) ≫ evenProjection := (Category.assoc _ _ _).symm
    _ = evenFactor ≫ evenProjection := congrArg (fun f => f ≫ evenProjection) h
    _ = 𝟙 N := Pi.lift_comp_π _ 0

private theorem unsigned_odd : parityVector ≫ (parityProductIso A).hom ≫ π 1 = 𝟙 N := by
  have h : (parityProductIso A).hom ≫ π 1 =
      (biprod.snd : parityProduct A ⟶ parityOddProduct A) ≫ oddProjection :=
    parityProductIso_hom_odd_π A 0
  exact (congrArg (fun f : parityProduct A ⟶ N => parityVector ≫ f) h).trans
    parity_odd_value

private theorem signed_odd : parityVector ≫ (paritySignIso A).hom ≫ π 1 = -𝟙 N := by
  have h : (paritySignIso A).hom ≫ π 1 =
      -((biprod.snd : parityProduct A ⟶ parityOddProduct A) ≫ oddProjection) :=
    paritySignIso_hom_odd_π A 0
  calc
    _ = parityVector ≫ (-((biprod.snd : parityProduct A ⟶ parityOddProduct A) ≫
        oddProjection)) := congrArg (fun f : parityProduct A ⟶ N => parityVector ≫ f) h
    _ = -(parityVector ≫ (biprod.snd : parityProduct A ⟶ parityOddProduct A) ≫
        oddProjection) := Preadditive.comp_neg _ _
    _ = -𝟙 N := congrArg (fun f : N ⟶ N => -f) parity_odd_value

private theorem signed_even : parityVector ≫ (paritySignIso A).hom ≫ π 0 = 𝟙 N := by
  have h : (paritySignIso A).hom ≫ π 0 =
      (biprod.fst : parityProduct A ⟶ parityEvenProduct A) ≫ evenProjection :=
    paritySignIso_hom_even_π A 0
  exact (congrArg (fun f : parityProduct A ⟶ N => parityVector ≫ f) h).trans
    parity_even_value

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
  change (𝟙 N) ≫ (𝟙 N) = 𝟙 N
  exact Category.id_comp _

end MathlibExtTest.SequentialLimOneIntegerSigns
