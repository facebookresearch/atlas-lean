/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Adjunction.SectionsComparison
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Tactic.NormNum

/-!
# Nonidentity sections comparisons

The coefficient map is multiplication by three on rational modules. Its raw
value at one is fixed before taking the native mate, which preserves that value
for the identity adjunctions. A second coefficient map multiplies by two and
checks literal naturality at the nonidentity point.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace MathlibExtTest.SectionsComparison

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev I : C ⥤ C := 𝟭 C
private def rawCoefficient : I ⟶ I ⋙ I :=
  (3 : ℤ) • I.rightUnitor.inv
private def scalarTwo : Q ⟶ Q :=
  ModuleCat.ofHom ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ))
private def comparison : I ⟶ I ⋙ I :=
  (Adjunction.id : I ⊣ I).sectionsComparison (Adjunction.id : I ⊣ I) I rawCoefficient

private theorem raw_value : (rawCoefficient.app Q).hom (1 : ℚ) = (3 : ℚ) := by
  change (3 : ℤ) • (1 : ℚ) = (3 : ℚ)
  norm_num

private theorem comparison_app : comparison.app Q = rawCoefficient.app Q := by
  have h := (Adjunction.id : I ⊣ I).sectionsComparison_counit
    (Adjunction.id : I ⊣ I) I rawCoefficient Q
  dsimp only [I, Functor.id_obj, Functor.comp_obj] at h
  simpa only [comparison, I, Adjunction.id_counit, NatTrans.id_app,
    Functor.id_obj, Functor.comp_obj, Functor.id_map,
    Category.comp_id] using h

example : (rawCoefficient.app Q).hom (1 : ℚ) = (3 : ℚ) := raw_value

example : rawCoefficient ≠ I.rightUnitor.inv := by
  intro h
  have hv := congrArg (fun e : I ⟶ I ⋙ I => (e.app Q).hom (1 : ℚ)) h
  rw [raw_value] at hv
  change (3 : ℚ) = 1 at hv
  norm_num at hv

example : (comparison.app Q).hom (1 : ℚ) = (3 : ℚ) := by
  rw [comparison_app]
  exact raw_value

example : (comparison.app Q ≫ scalarTwo).hom (1 : ℚ) = (6 : ℚ) := by
  rw [comparison_app]
  change (2 : ℚ) * ((3 : ℤ) • (1 : ℚ)) = (6 : ℚ)
  norm_num

example : (scalarTwo ≫ comparison.app Q).hom (1 : ℚ) = (6 : ℚ) := by
  rw [comparison_app]
  change (3 : ℤ) • ((2 : ℚ) * (1 : ℚ)) = (6 : ℚ)
  norm_num

example : scalarTwo ≫ comparison.app Q = comparison.app Q ≫ (I ⋙ I).map scalarTwo :=
  comparison.naturality scalarTwo

section UniverseLifted

universe uObj vHom

attribute [local instance] uliftCategory

private abbrev Lifted.{vHom, uObj} := ULiftHom.{vHom} (ULift.{uObj} C)
private abbrev liftEquivalence.{vHom, uObj} : C ≌ Lifted.{vHom, uObj} :=
  ULiftHomULiftCategory.equiv.{vHom, uObj} C
private abbrev L.{vHom, uObj} : C ⥤ Lifted.{vHom, uObj} :=
  liftEquivalence.{vHom, uObj}.functor
private abbrev R.{vHom, uObj} : Lifted.{vHom, uObj} ⥤ C :=
  liftEquivalence.{vHom, uObj}.inverse

/-- The same raw coefficient acts in a category with separately lifted object
and morphism universes, before any mate is taken. -/
private def liftedCoefficient.{vHom, uObj} : L.{vHom, uObj} ⟶ I ⋙ L.{vHom, uObj} :=
  L.{vHom, uObj}.leftUnitor.inv ≫ whiskerRight ((3 : ℤ) • (𝟙 I)) L.{vHom, uObj}

private def liftedComparison.{vHom, uObj} : I ⟶ L.{vHom, uObj} ⋙ R.{vHom, uObj} :=
  (Adjunction.id : I ⊣ I).sectionsComparison
    liftEquivalence.{vHom, uObj}.toAdjunction L.{vHom, uObj}
    liftedCoefficient.{vHom, uObj}

private theorem lifted_raw_value.{vHom, uObj} :
    (liftedCoefficient.{vHom, uObj}.app Q).down.hom (1 : ℚ) = (3 : ℚ) := by
  change (3 : ℤ) • (1 : ℚ) = (3 : ℚ)
  norm_num

private theorem lifted_comparison_value.{vHom, uObj} :
    (liftedComparison.{vHom, uObj}.app Q).hom (1 : ℚ) = (3 : ℚ) := by
  have h := (Adjunction.id : I ⊣ I).sectionsComparison_counit
    liftEquivalence.{vHom, uObj}.toAdjunction L.{vHom, uObj}
      liftedCoefficient.{vHom, uObj} Q
  have hv := congrArg
    (fun f : L.{vHom, uObj}.obj Q ⟶ L.{vHom, uObj}.obj Q => f.down.hom (1 : ℚ)) h
  change (liftedComparison.{vHom, uObj}.app Q).hom (1 : ℚ) =
    (liftedCoefficient.{vHom, uObj}.app Q).down.hom (1 : ℚ) at hv
  exact hv.trans lifted_raw_value.{vHom, uObj}

example : (liftedCoefficient.{vHom, uObj}.app Q).down.hom (1 : ℚ) = (3 : ℚ) :=
  lifted_raw_value.{vHom, uObj}

example : liftedCoefficient.{vHom, uObj} ≠ L.{vHom, uObj}.leftUnitor.inv := by
  intro h
  have hv := congrArg
    (fun e : L.{vHom, uObj} ⟶ I ⋙ L.{vHom, uObj} => (e.app Q).down.hom (1 : ℚ)) h
  rw [lifted_raw_value.{vHom, uObj}] at hv
  change (3 : ℚ) = 1 at hv
  norm_num at hv

example : (liftedComparison.{vHom, uObj}.app Q).hom (1 : ℚ) = (3 : ℚ) :=
  lifted_comparison_value.{vHom, uObj}

example :
    (liftedComparison.{vHom, uObj}.app Q ≫
      (L.{vHom, uObj} ⋙ R.{vHom, uObj}).map scalarTwo).hom (1 : ℚ) = (6 : ℚ) := by
  change (2 : ℚ) * (((liftedComparison.{vHom, uObj}.app Q).hom (1 : ℚ)) : ℚ) = (6 : ℚ)
  rw [lifted_comparison_value.{vHom, uObj}]
  norm_num

example : scalarTwo ≫ liftedComparison.{vHom, uObj}.app Q =
    liftedComparison.{vHom, uObj}.app Q ≫ (L.{vHom, uObj} ⋙ R.{vHom, uObj}).map scalarTwo :=
  liftedComparison.{vHom, uObj}.naturality scalarTwo

end UniverseLifted

universe uA vA uC vC uD vD

example {A : Type uA} {C : Type uC} {D : Type uD}
    [Category.{vA} A] [Category.{vC} C] [Category.{vD} D]
    {c₁ : A ⥤ C} {Γ₁ : C ⥤ A} {c₂ : A ⥤ D} {Γ₂ : D ⥤ A}
    (a₁ : c₁ ⊣ Γ₁) (a₂ : c₂ ⊣ Γ₂) (L : C ⥤ D) (e : c₂ ⟶ c₁ ⋙ L) (X : C) :
    c₂.map ((a₁.sectionsComparison a₂ L e).app X) ≫ a₂.counit.app (L.obj X) =
      e.app (Γ₁.obj X) ≫ L.map (a₁.counit.app X) :=
  a₁.sectionsComparison_counit a₂ L e X

end MathlibExtTest.SectionsComparison
