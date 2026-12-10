/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.RepresentedSourceIsomorphisms

/-!
# Actual transformation squares and representing-source coherence

A commuting square of actual natural transformations between represented functors gives the
contravariant square of its native Yoneda source maps. This square is already visible on actual
positive resolution cycles and their quotient representatives. Native Ext maps and derived-Hom
comparisons preserve it. A change of ordinary representation is the identity transformation
specialization, with its actual representing-object isomorphisms.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CategoryTheory.AdditiveHomRepresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  {Z Z' W W' : C} {G G' H H' : C ⥤ AddCommGrpCat.{w}}
  (ρ : AdditiveHomRepresentation Z G) (ρ' : AdditiveHomRepresentation Z' G')
  (σ : AdditiveHomRepresentation W H) (σ' : AdditiveHomRepresentation W' H')

/-- An actual commuting transformation square gives the contravariant representing-object square.
Only the original transformation-square equation is an input. -/
theorem representingMap_square (α : G ⟶ G') (β : H ⟶ H')
    (η : G ⟶ H) (η' : G' ⟶ H') (h : α ≫ η' = η ≫ β) :
    ρ'.representingMap σ' η' ≫ ρ.representingMap ρ' α =
      σ.representingMap σ' β ≫ ρ.representingMap σ η := by
  have hs := congrArg (fun θ : G ⟶ H' => ρ.representingMap σ' θ) h
  rw [ρ.representingMap_comp ρ' σ', ρ.representingMap_comp σ σ'] at hs
  exact hs

/-- The native source map is independent of how an actual composite transformation is written. -/
theorem representingMap_composite_eq (α : G ⟶ G') (β : H ⟶ H')
    (η : G ⟶ H) (η' : G' ⟶ H') (h : α ≫ η' = η ≫ β) :
    ρ.representingMap σ' (α ≫ η') = ρ.representingMap σ' (η ≫ β) :=
  congrArg (ρ.representingMap σ') h

section Ext

variable [HasExt.{w} C]

/-- Native Ext source maps preserve the actual transformation square. -/
theorem extTransformation_square (α : G ⟶ G') (β : H ⟶ H')
    (η : G ⟶ H) (η' : G' ⟶ H') (h : α ≫ η' = η ≫ β) (n : ℕ) :
    ρ.extTransformation ρ' α n ≫ ρ'.extTransformation σ' η' n =
      ρ.extTransformation σ η n ≫ σ.extTransformation σ' β n := by
  rw [← ρ.extTransformation_comp ρ' σ', ← ρ.extTransformation_comp σ σ', h]

/-- The native Ext square holds on every actual class, without a comparison premise. -/
theorem extTransformation_square_apply (α : G ⟶ G') (β : H ⟶ H')
    (η : G ⟶ H) (η' : G' ⟶ H') (h : α ≫ η' = η ≫ β)
    (Q : C) (n : ℕ) (x : Abelian.Ext.{w} Z Q n) :
    (ρ'.extTransformation σ' η' n).app Q ((ρ.extTransformation ρ' α n).app Q x) =
      (σ.extTransformation σ' β n).app Q ((ρ.extTransformation σ η n).app Q x) :=
  ConcreteCategory.congr_hom
    (congrArg
      (fun θ : Abelian.extFunctorObj.{w} Z n ⟶ Abelian.extFunctorObj.{w} W' n => θ.app Q)
      (ρ.extTransformation_square ρ' σ σ' α β η η' h n)) x

/-- Native represented Ext transformations form an additive map on transformation spaces. -/
def extTransformationAddHom (n : ℕ) :
    (G ⟶ H) →+ (Abelian.extFunctorObj.{w} Z n ⟶ Abelian.extFunctorObj.{w} W n) where
  toFun := fun η => ρ.extTransformation σ η n
  map_zero' := ρ.extTransformation_zero σ n
  map_add' := fun η θ => ρ.extTransformation_add σ η θ n

/-- Integer scalar multiplication of represented transformations retains the native Ext scalar. -/
theorem extTransformation_zsmul (η : G ⟶ H) (r : ℤ) (n : ℕ) :
    ρ.extTransformation σ (r • η) n = r • ρ.extTransformation σ η n :=
  map_zsmul (ρ.extTransformationAddHom σ n) r η

end Ext

section Derived

variable [EnoughInjectives C] [HasExt.{w} C]
  [G.Additive] [G'.Additive] [H.Additive] [H'.Additive]

/-- The actual transformation square is visible before homology, on the represented positive
resolution cycles themselves. -/
theorem positive_cycle_square (α : G ⟶ G') (β : H ⟶ H')
    (η : G ⟶ H) (η' : G' ⟶ H') (h : α ≫ η' = η ≫ β)
    (Q : C) (n : ℕ) (z : Abelian.resolvedPositiveCycles G Q n) :
    ρ'.sourcePositiveCycleMap σ' (ρ'.representingMap σ' η') Q n
        (ρ.sourcePositiveCycleMap ρ' (ρ.representingMap ρ' α) Q n z) =
      σ.sourcePositiveCycleMap σ' (σ.representingMap σ' β) Q n
        (ρ.sourcePositiveCycleMap σ (ρ.representingMap σ η) Q n z) := by
  rw [ρ.sourcePositiveCycleMap_comp ρ' σ', ρ.sourcePositiveCycleMap_comp σ σ',
    ρ.representingMap_square ρ' σ σ' α β η η' h]

/-- Its quotient representative retains the same actual square, via the native cycle charts. -/
theorem positive_quotient_square_mk (α : G ⟶ G') (β : H ⟶ H')
    (η : G ⟶ H) (η' : G' ⟶ H') (h : α ≫ η' = η ≫ β)
    (Q : C) (n : ℕ) (z : Abelian.resolvedPositiveCycles G Q n) :
    ρ'.sourcePositiveQuotientMap σ' (ρ'.representingMap σ' η') Q n
        (ρ.sourcePositiveQuotientMap ρ' (ρ.representingMap ρ' α) Q n
          (QuotientAddGroup.mk z)) =
      σ.sourcePositiveQuotientMap σ' (σ.representingMap σ' β) Q n
        (ρ.sourcePositiveQuotientMap σ (ρ.representingMap σ η) Q n
          (QuotientAddGroup.mk z)) := by
  rw [sourcePositiveQuotientMap_mk, sourcePositiveQuotientMap_mk,
    sourcePositiveQuotientMap_mk, sourcePositiveQuotientMap_mk,
    ρ.positive_cycle_square ρ' σ σ' α β η η' h]

/-- Both paths in an actual transformation square yield the same represented derived class. -/
theorem comparison_square_apply (α : G ⟶ G') (β : H ⟶ H')
    (η : G ⟶ H) (η' : G' ⟶ H') (h : α ≫ η' = η ≫ β)
    (Q : C) (n : ℕ) (x : Abelian.Ext.{w} Z Q n) :
    σ'.comparison Q n
        ((ρ'.extTransformation σ' η' n).app Q ((ρ.extTransformation ρ' α n).app Q x)) =
      σ'.comparison Q n
        ((σ.extTransformation σ' β n).app Q ((ρ.extTransformation σ η n).app Q x)) :=
  congrArg (σ'.comparison Q n) (ρ.extTransformation_square_apply ρ' σ σ' α β η η' h Q n x)

/-- The comparison square has the two actual derived-transformation paths as its values. -/
theorem comparison_square_derived (α : G ⟶ G') (β : H ⟶ H')
    (η : G ⟶ H) (η' : G' ⟶ H') (h : α ≫ η' = η ≫ β)
    (Q : C) (n : ℕ) (x : Abelian.Ext.{w} Z Q n) :
    (NatTrans.rightDerived η' n).app Q
        ((NatTrans.rightDerived α n).app Q (ρ.comparison Q n x)) =
      (NatTrans.rightDerived β n).app Q
        ((NatTrans.rightDerived η n).app Q (ρ.comparison Q n x)) := by
  have hs := ρ.comparison_square_apply ρ' σ σ' α β η η' h Q n x
  rw [ρ'.comparison_transformation_apply σ', ρ.comparison_transformation_apply ρ',
    σ.comparison_transformation_apply σ', ρ.comparison_transformation_apply σ] at hs
  exact hs

/-- Adding an actual coefficient map retains the same derived square through target naturality. -/
theorem comparison_square_coefficient (α : G ⟶ G') (β : H ⟶ H')
    (η : G ⟶ H) (η' : G' ⟶ H') (h : α ≫ η' = η ≫ β)
    {Q Q' : C} (f : Q ⟶ Q') (n : ℕ) (x : Abelian.Ext.{w} Z Q n) :
    (H'.rightDerived n).map f
        ((NatTrans.rightDerived η' n).app Q
          ((NatTrans.rightDerived α n).app Q (ρ.comparison Q n x))) =
      (H'.rightDerived n).map f
        ((NatTrans.rightDerived β n).app Q
          ((NatTrans.rightDerived η n).app Q (ρ.comparison Q n x))) :=
  congrArg ((H'.rightDerived n).map f) (ρ.comparison_square_derived ρ' σ σ' α β η η' h Q n x)

end Derived

/-- Changing both ordinary representations gives the actual conjugacy square of representing
maps. The isomorphisms come from identity transformations of the same two functors. -/
theorem changeRepresentation_square
    (ρ₂ : AdditiveHomRepresentation Z' G) (σ₂ : AdditiveHomRepresentation W' H)
    (η : G ⟶ H) :
    ρ₂.representingMap σ₂ η ≫ (ρ.changeRepresentation ρ₂).hom =
      (σ.changeRepresentation σ₂).hom ≫ ρ.representingMap σ η := by
  have h : (𝟙 G) ≫ η = η ≫ (𝟙 H) := by rw [Category.id_comp, Category.comp_id]
  exact ρ.representingMap_square ρ₂ σ σ₂ (𝟙 G) (𝟙 H) η η h

end CategoryTheory.AdditiveHomRepresentation
