/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import MathlibExt.CategoryTheory.Tensor.Fusion

/-! # Semisimple module category over a fusion category -/

@[expose] public section

namespace WantedExt.Physics

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MetaMathlibExt
open scoped MonoidalLeftAction

universe u v w

/-- The componentwise left action of a monoidal category on the product of two categories with
left actions: the direct sum of two module categories. -/
private instance prodLeftAction {C : Type*} [Category C] [MonoidalCategory C]
    {M₁ M₂ : Type*} [Category M₁] [Category M₂] [MonoidalLeftAction C M₁]
    [MonoidalLeftAction C M₂] : MonoidalLeftAction C (M₁ × M₂) where
  actionObj c m := (c ⊙ₗ m.1, c ⊙ₗ m.2)
  actionHomLeft f m := (f ⊵ₗ m.1, f ⊵ₗ m.2)
  actionHomRight c _ _ g := (c ⊴ₗ g.1, c ⊴ₗ g.2)
  actionHom f g := (f ⊙ₗₘ g.1, f ⊙ₗₘ g.2)
  actionAssocIso c c' m := Iso.prod (αₗ c c' m.1) (αₗ c c' m.2)
  actionUnitIso m := Iso.prod (λₗ m.1) (λₗ m.2)
  actionHom_def f g := Prod.ext (MonoidalLeftAction.actionHom_def f g.1)
    (MonoidalLeftAction.actionHom_def f g.2)
  actionHomRight_id c m := Prod.ext (MonoidalLeftAction.actionHomRight_id c m.1)
    (MonoidalLeftAction.actionHomRight_id c m.2)
  id_actionHomLeft c m := Prod.ext (MonoidalLeftAction.id_actionHomLeft c m.1)
    (MonoidalLeftAction.id_actionHomLeft c m.2)
  actionHom_comp f₁ f₂ g₁ g₂ := Prod.ext (MonoidalLeftAction.actionHom_comp f₁ f₂ g₁.1 g₂.1)
    (MonoidalLeftAction.actionHom_comp f₁ f₂ g₁.2 g₂.2)
  actionAssocIso_hom_naturality f g h :=
    Prod.ext (MonoidalLeftAction.actionAssocIso_hom_naturality f g h.1)
      (MonoidalLeftAction.actionAssocIso_hom_naturality f g h.2)
  actionUnitIso_hom_naturality f :=
    Prod.ext (MonoidalLeftAction.actionUnitIso_hom_naturality f.1)
      (MonoidalLeftAction.actionUnitIso_hom_naturality f.2)
  whiskerLeft_actionHomLeft c _ _ f m :=
    Prod.ext (MonoidalLeftAction.whiskerLeft_actionHomLeft c f m.1)
      (MonoidalLeftAction.whiskerLeft_actionHomLeft c f m.2)
  whiskerRight_actionHomLeft c f m :=
    Prod.ext (MonoidalLeftAction.whiskerRight_actionHomLeft c f m.1)
      (MonoidalLeftAction.whiskerRight_actionHomLeft c f m.2)
  associator_actionHom c₁ c₂ c₃ m :=
    Prod.ext (MonoidalLeftAction.associator_actionHom c₁ c₂ c₃ m.1)
      (MonoidalLeftAction.associator_actionHom c₁ c₂ c₃ m.2)
  leftUnitor_actionHom c m := Prod.ext (MonoidalLeftAction.leftUnitor_actionHom c m.1)
    (MonoidalLeftAction.leftUnitor_actionHom c m.2)
  rightUnitor_actionHom c m := Prod.ext (MonoidalLeftAction.rightUnitor_actionHom c m.1)
    (MonoidalLeftAction.rightUnitor_actionHom c m.2)

/-- **Semisimple module category over a fusion category.** Let `F` be an algebraically closed
field and `C` a fusion category over `F` (`Fusion F C`). A left action of `C` on a category `M` is
Mathlib's `MonoidalLeftAction C M`: the action bifunctor `c ⊙ₗ m` on objects and morphisms, the
natural module associativity isomorphism `αₗ c c' m : (c ⊗ c') ⊙ₗ m ≅ c ⊙ₗ (c' ⊙ₗ m)` and the
natural module unit isomorphism `λₗ m : 𝟙_ C ⊙ₗ m ≅ m`, with the module pentagon
(`associator_actionHom`) and triangle (`rightUnitor_actionHom`). The class also lists the
bifunctoriality and naturality equations and the compatibility with whiskering and with the left
unitor. The categories `M`, `M₁` and `M₂` below have objects in `Type u` and morphisms in `Type v`,
as `C` does. The specification has three parts.

* For an `F`-linear abelian category `M` with a left action of `C`, `IsFiniteSemisimple M` holds
  exactly when `M` is semisimple (`SemisimpleCategory`), has finitely many isomorphism classes of
  simple objects (representatives `S i`, `i < n`, every simple object isomorphic to exactly one),
  has finite-dimensional Hom spaces over `F`, and the action is `F`-bilinear: each functor
  `c ⊙ₗ -` and each functor `- ⊙ₗ m` is additive and `F`-linear.
* For the same data, `IsIndecomposable M` holds exactly when `M` has a nonzero object and is not
  equivalent to the direct sum of two nonzero module categories: there are no categories `M₁` and
  `M₂` with left actions of `C`, each with a nonzero object, and an equivalence `M ≌ M₁ × M₂` whose
  functor is a module functor (`Functor.LeftLinear`) for the componentwise action on `M₁ × M₂`.
  A module functor in Mathlib's `Functor.LeftLinear` carries natural isomorphisms
  `c ⊙ₗ G m ≅ G (c ⊙ₗ m)` compatible with `αₗ` and `λₗ`; with `Functor.Linear F` it is a module
  functor in the page's sense.
* The regular module category, `C` acting on itself by the tensor product (`selfLeftAction`), is
  indecomposable.

The hypothesis `_hF` specifies the algebraically closed setting; the types and formulas do not
need it.

Source: V. Ostrik, "Module categories, weak Hopf algebras and modular invariants", Transform.
Groups 8 (2003), 177–206, <https://doi.org/10.1007/s00031-003-0515-6>, read in
arXiv:math/0111139v1, §2.2–2.3: the standing convention of abelian semisimple categories over a
field with finite-dimensional Hom spaces (§2.2), Definition 6 (a module category: an exact action
bifunctor with associativity and unit isomorphisms satisfying the pentagon and the triangle),
Example (i) (a monoidal category is a module category over itself) and Definition 7 (module
functors, equivalence of module categories by a module functor with invertible structure maps that
is an equivalence, the direct sum `M₁ × M₂` with the coordinatewise structure, and indecomposable
module categories). The finiteness of the set of simple objects and the bilinearity of the action
are the page's conditions. The source does not prove that the regular module category is
indecomposable. -/
public def_wanted semisimpleModuleCategory (F : Type w) [Field F] [_hF : IsAlgClosed F]
    (C : Type u) [Category.{v} C] [Fusion F C] :
    { spec : ((M : Type u) → [Category.{v} M] → [Abelian M] → [Linear F M] →
          [MonoidalLeftAction C M] → Prop) ×
        ((M : Type u) → [Category.{v} M] → [Abelian M] → [Linear F M] →
          [MonoidalLeftAction C M] → Prop) //
      let (IsFiniteSemisimple, IsIndecomposable) := spec
      (∀ (M : Type u) [Category.{v} M] [Abelian M] [Linear F M] [MonoidalLeftAction C M],
        IsFiniteSemisimple M ↔
          SemisimpleCategory M ∧
          (∃ (n : ℕ) (S : Fin n → M), (∀ i, Simple (S i)) ∧
            ∀ T : M, Simple T → ∃! i, Nonempty (T ≅ S i)) ∧
          (∀ X Y : M, FiniteDimensional F (X ⟶ Y)) ∧
          (∀ c : C, (MonoidalLeftAction.actionLeft M c).Additive ∧
            (MonoidalLeftAction.actionLeft M c).Linear F) ∧
          (∀ m : M, (MonoidalLeftAction.actionRight C m).Additive ∧
            (MonoidalLeftAction.actionRight C m).Linear F)) ∧
      (∀ (M : Type u) [Category.{v} M] [Abelian M] [Linear F M] [MonoidalLeftAction C M],
        IsIndecomposable M ↔
          (∃ m : M, ¬ IsZero m) ∧
          ¬ ∃ (M₁ M₂ : Type u) (_ : Category.{v} M₁) (_ : Category.{v} M₂)
              (_ : MonoidalLeftAction C M₁) (_ : MonoidalLeftAction C M₂),
            (∃ m₁ : M₁, ¬ IsZero m₁) ∧ (∃ m₂ : M₂, ¬ IsZero m₂) ∧
            ∃ E : M ≌ M₁ × M₂, Nonempty (E.functor.LeftLinear C)) ∧
      IsIndecomposable C }

end WantedExt.Physics
